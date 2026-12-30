module
public import QTestsVectors
public import QWindow
public import QPathBasics

/-! Compress the central level integrals to finite measures on the
majority and minority partitions. Only the two marginal laws are needed. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Tests
open Walk Cuts Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge Finset
open MeasureTheory Disc Paths ActualGrid
open scoped Classical RealInnerProductSpace
set_option maxHeartbeats 1100000
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
    (m : Reduction.Model G) (v : Index m.K)

abbrev W := fullWindow m.layout (Partition.start Q) v
abbrev mid := median m (Partition.start Q) v

def sample (b : Bool) (s : ℝ) : Mass (PartitionBits (P ⊕ Q)) :=
  if s < mid m v then
    if b then patterns v m.layout.Z s else patterns v m.layout.U (-s)
  else
    if b then patterns v m.layout.U (-s) else patterns v m.layout.Z s

lemma sample_one (b : Bool) (s : ℝ) : (sample m v b s).total = 1 := by
  unfold sample; split <;> split <;> exact patterns_one _ _ _

lemma sampled_int (b : Bool) (g : PartitionBits (P ⊕ Q) → ℝ) :
    IntegrableOn (fun s => (sample m v b s).E g) (W m v) := by
  have h : Measurable fun s => (sample m v b s).E g := by
    have hr := patterns_meas v m.layout.Z g
    have hc : Measurable fun s => (patterns v m.layout.U (-s)).E g :=
      (patterns_meas v m.layout.U g).comp measurable_id.neg
    cases b
    · simpa only [sample,Bool.false_eq_true,ite_false,apply_ite Mass.E,ite_apply] using
        hc.ite (measurableSet_Iio (a:=mid m v)) hr
    · simpa only [sample,ite_true,apply_ite Mass.E,ite_apply] using
        hr.ite (measurableSet_Iio (a:=mid m v)) hc
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i => |g i|) univ_nonempty
  have hi : IntegrableOn (fun _ => |g j|) (W m v) :=
    integrableOn_const (finiteWindow _ _ _)
  apply hi.mono' h.aestronglyMeasurable
  refine Filter.Eventually.of_forall fun s => ?_
  rw [Real.norm_eq_abs,abs_le]
  constructor
  · have a := (sample m v b s).mono (f := fun _ => -|g j|) (g := g)
      fun t => (abs_le.mp (hj t (mem_univ _))).1
    rwa [Mass.const,sample_one,mul_one] at a
  · have a := (sample m v b s).mono (g := fun _ => |g j|) (f := g)
      fun t => (abs_le.mp (hj t (mem_univ _))).2
    rwa [Mass.const,sample_one,mul_one] at a

def localMass (b : Bool) : Mass (PartitionBits (P ⊕ Q)) where
  set := univ
  w i := ∫ s in W m v, (sample m v b s).E fun j => bit (j=i)
  pos _ := integral_nonneg fun _ => Mass.nn _ fun _ => bit_nn _

lemma local_E (b : Bool) (g : PartitionBits (P ⊕ Q) → ℝ) :
    (localMass m v b).E g = ∫ s in W m v, (sample m v b s).E g := by
  unfold localMass Mass.E
  let f (i : PartitionBits (P ⊕ Q)) (s : ℝ) := (sample m v b s).E (fun j => bit (j=i)) * g i
  change (∑ i, (∫ s in W m v, (sample m v b s).E (fun j => bit (j=i))) * g i) = _
  simp_rw [←integral_mul_const]
  rw [←integral_finsetSum _ (f:=f) (fun i _ => (sampled_int m v b _).mul_const _)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun s => ?_
  simp only [f,Mass.E,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem i (mem_univ _) (by
    intro j _ h; simp only [bit_not (Ne.symm h),mul_zero,zero_mul]),bit_of rfl,mul_one]

def samples (b : Bool) : Mass (PartitionBits (P ⊕ Q)) where
  set := univ
  w i := (weights m.primes).E fun u => (localMass m u b).w i
  pos _ := Mass.nn _ fun u => (localMass m u b).pos _

lemma samples_E (b : Bool) (g : PartitionBits (P ⊕ Q) → ℝ) :
    (samples m b).E g = (weights m.primes).E fun u =>
      ∫ s in W m u, (sample m u b s).E g := by
  simp_rw [←local_E m]
  simp only [samples,Mass.E,localMass,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

lemma samples_size (b : Bool) : (samples m b).total ≤ (m.S+1)/tau := by
  apply le_trans _ (QWin.size m (Partition.start Q))
  rw [Mass.total,samples_E]
  apply Mass.mono
  intro u
  change (∫ s in W m u, (sample m u b s).total) ≤ _
  simp only [sample_one,W,window,setIntegral_const,Real.volume_real_Icc,smul_eq_mul,mul_one]
  exact le_of_eq (max_eq_left (sub_nonneg.mpr (ordered m (Partition.start Q) u)))

variable (π : Partition Q)

lemma samples_add (g : PartitionBits (P ⊕ Q) → ℝ) :
    (samples m true).E g + (samples m false).E g = (weights m.primes).E fun u =>
      ∫ s in fullWindow m.layout π u, (patterns u m.layout.Z s).E g +
        (patterns u m.layout.U (-s)).E g := by
  rw [samples_E,samples_E,←Mass.add]
  apply Mass.cong
  intro u
  rw [←integral_add (sampled_int m u true g) (sampled_int m u false g),QWin.independent]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun s => ?_
  unfold sample
  by_cases h : s < mid m u <;> simp [h,add_comm]

lemma samples_score :
    (samples m true).E (score G π) + (samples m false).E (score G π) =
      ActualGrid.total m.layout π (fun t _ => score G π t.1 + score G π t.2) := by
  rw [samples_add m π]
  unfold ActualGrid.total
  apply Mass.cong
  intro u
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun s => ?_
  simp only [avg,gridsAt,parE,Mass.add,Mass.const,patterns_one,mul_one]

lemma samples_gap :
    (samples m true).E (gap G π) + (samples m false).E (gap G π) =
      centralEnergy m.layout π := samples_add m π _

end RichCircles.Quant.Tests
end
