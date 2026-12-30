module
public import QTailBase
public import QPathIncident

/-! Finite measures on the nonconstant labels of an unbounded set of thresholds. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Tail
open Cuts Walk Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge MeasureTheory Disc QWin Finset
open Paths ActualGrid
open scoped Classical
set_option maxHeartbeats 900000
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
  (m : Reduction.Model G) (π : Partition Q) (v : Index m.K)
set_option linter.unusedSectionVars false

lemma noise_int : Integrable (noise m π v) := by
  let F := fun e : P × Q => if G.edge e.1 e.2 then badAt m π v e else (fun _ => (0:ℝ))
  have hi (e : P × Q) : Integrable (F e) := by
    unfold F
    split
    · exact bad_int m π v ‹_›
    · exact integrable_zero _ _ _
  apply (Finish.exchange G.inc F hi).1.congr
  apply Filter.Eventually.of_forall
  intro s
  unfold noise avg I Edge.failure
  rw [swapLaw]
  apply Layout.incCongr
  intro x q hx
  simp only [F,hx,ite_true]; rfl

def Valid (G : Graph P Q) (F : Lab P Q → ℝ) := ∀ i, ell G i = 0 → F i = 0
lemma individual (x : P ⊕ Q) : ∃ k : ℝ, 0 < k ∧ ∀ i, k*miss G x i ≤ ell G i := by
  cases x with
  | inl x =>
    refine ⟨G.wp x,div_pos (G.dx_pos x) G.edge_pos,fun i => ?_⟩
    rw [ell,Edge.massEq]
    apply le_trans _ (le_add_of_nonneg_right (G.κ.nonneg fun _ => bit_nn _))
    exact single_le_sum (f := fun y => G.wp y * miss G (.inl y) i)
      (fun y _ => mul_nonneg (G.wp_nn _) (bit_nn _)) (mem_univ _)
  | inr q =>
    refine ⟨G.wq q,div_pos (G.dq_pos q) G.edge_pos,fun i => ?_⟩
    rw [ell,Edge.massEq]
    apply le_trans _ (le_add_of_nonneg_left (G.μ.nonneg fun _ => bit_nn _))
    exact single_le_sum (f := fun r => G.wq r * miss G (.inr r) i)
      (fun r _ => mul_nonneg (G.wq_nn _) (bit_nn _)) (mem_univ _)


lemma same (i : Lab P Q) (hi : ell G i = 0) (x : P ⊕ Q) : i x = dom G i := by
  by_contra h
  obtain ⟨k,hk,he⟩ := individual (G := G) x
  have t := he i
  rw [miss,Finish.I,bit_of h,mul_one,hi] at t
  exact hk.not_ge t

lemma miss_ok (x : P ⊕ Q) : Valid G (miss G x) := fun i hi => bit_not (not_not.mpr (same i hi x))
lemma both_ok (e : P × Q) : Valid G (both G e) :=
  fun i hi => bit_not (fun h => h.1 (same i hi _))
lemma j_ok : Valid G (J G) := by
  intro i hi
  unfold J
  simp only [show ∀ e, both G e i = 0 from fun e => both_ok e i hi,Law.const]
lemma test_ok (x q y : P ⊕ Q) : Valid G (testScore x q y) := by
  intro i hi
  norm_num [testScore,Walk.pathScore,eqScore,same i hi]

def atom (G : Graph P Q) (i j : Lab P Q) := bit (j=i ∧ ell G i ≠ 0)
def wt (i : Lab P Q) (s : ℝ) := (major m π v s).E (atom G i)
lemma wt0 (i : Lab P Q) (s : ℝ) : 0 ≤ wt m π v i s := Mass.nn _ fun _ => bit_nn _

lemma wt_int (h : High G) (i : Lab P Q) : Integrable (wt m π v i) := by
  by_cases z : ell G i = 0
  · have e : wt m π v i = (fun _ => 0) := by funext s; unfold wt atom; simp [z,bit,Mass.const]
    rw [e]; exact integrable_zero _ _ _
  have t := (((m.integrals v).1.add (noise_int m π v)).const_mul 8).div_const (ell G i)
  apply t.mono' (meas m π v _).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro s
  change ‖wt m π v i s‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (wt0 m π v i s)]
  apply (le_div_iff₀ (lt_of_le_of_ne (ell_nn i) (Ne.symm z))).mpr
  rw [wt,←Mass.right]
  refine le_trans (Mass.mono _ ?_) (ell_avg m π v h s)
  intro j
  by_cases hj : j = i
  · subst j; rw [atom,bit_of ⟨rfl,z⟩,one_mul]
  · rw [atom,bit_not (fun t => hj t.1),zero_mul]; exact ell_nn _

def pool (A : Index m.K → Set ℝ) : Mass (Lab P Q) where
  set := univ
  w i := (weights m.primes).E fun u => ∫ s in A u, wt m π u i s
  pos i := Mass.nn _ fun u => integral_nonneg (wt0 m π u i)


lemma sum_eq {F : Lab P Q → ℝ} (hf : Valid G F) (s : ℝ) :
    ∑ i, wt m π v i s * F i = (major m π v s).E F := by
  unfold wt Mass.E
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [←mul_sum,sum_eq_single_of_mem j (mem_univ _) (by
    intro i _ h; rw [atom,bit_not (fun t => h t.1.symm),zero_mul])]
  by_cases z : ell G j = 0
  · rw [hf j z,mul_zero]
  · rw [atom,bit_of ⟨rfl,z⟩,one_mul]

lemma integr (h : High G) {F : Lab P Q → ℝ} (hf : Valid G F) :
    Integrable fun s => (major m π v s).E F := by
  simp_rw [← sum_eq m π v hf]
  exact integrable_finsetSum _ fun i _ => (wt_int m π v h i).mul_const _

lemma pool_E (h : High G) (A : Index m.K → Set ℝ) {F : Lab P Q → ℝ} (hf : Valid G F) :
    (pool m π A).E F =
      (weights m.primes).E fun u => ∫ s in A u, (major m π u s).E F := by
  have ht (u : Index m.K) : (∫ s in A u, (major m π u s).E F) =
      ∑ i, (∫ s in A u, wt m π u i s) * F i := by
    simp_rw [← sum_eq m π u hf]
    rw [integral_finsetSum _ (f := fun i s => wt m π u i s * F i)
      (fun i _ => ((wt_int m π u h i).integrableOn.mul_const _))]
    simp only [integral_mul_const]
  simp_rw [ht]
  simp only [Mass.E,pool,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

def out (v : Index m.K) := (fullWindow m.layout π v)ᶜ
def far (v : Index m.K) := out m π v ∩ {s | m.f v s < sigma}
def bd (v : Index m.K) := out m π v ∩ {s | sigma ≤ m.f v s}
abbrev allM := pool m π (out m π)
abbrev farM := pool m π (far m π)
abbrev bdM := pool m π (bd m π)

lemma bd_eq : bdM m π = bdM m (Partition.start Q) := by
  unfold bdM pool bd out wt
  simp_rw [independent m π,major_eq m π]


lemma out_meas : MeasurableSet (out m π v) := (measWindow _ _ _).compl
lemma f_meas : Measurable (m.f v) := by
  let π₀ := Partition.start Q
  let p := (m.layout.sampler π₀).ord v
  have e : m.f v = fun s => min (1 - cdf p s) (cdf p s) := by
    funext s
    refine Eq.trans (show m.f v s = minority p s from (m.layout.edgeMinority π₀ v s).symm) ?_
    unfold minority
    have t := complement ((m.layout.sampler π₀).ord_one v) s
    rw [eq_sub_of_add_eq t]
  rw [e]
  exact (measurable_const.sub (increasing p).measurable).min (increasing p).measurable

lemma bd_meas : MeasurableSet (bd m π v) :=
  (out_meas m π v).inter (measurableSet_le measurable_const (f_meas m v))
lemma far_meas : MeasurableSet (far m π v) :=
  (out_meas m π v).inter (measurableSet_lt (f_meas m v) measurable_const)

lemma pool_split (h : High G) (F : Lab P Q → ℝ) :
    (allM m π).E F = (farM m π).E F + (bdM m π).E F := by
  have e (i : Lab P Q) : (allM m π).w i = (farM m π).w i + (bdM m π).w i := by
    unfold allM farM bdM pool
    dsimp only
    rw [←Mass.add]
    apply Mass.cong
    intro u
    have d : Disjoint (far m π u) (bd m π u) :=
      Set.disjoint_left.mpr (fun s a b => (not_lt.mpr (show sigma ≤ m.f u s from b.2)) a.2)
    have eq : far m π u ∪ bd m π u = out m π u := by
      ext s
      exact ⟨fun t => t.elim And.left And.left,fun t =>
        (lt_or_ge (m.f u s) sigma).imp (And.intro t) (And.intro t)⟩
    rw [← setIntegral_union d (bd_meas m π u) (wt_int m π u h i).integrableOn
      (wt_int m π u h i).integrableOn,eq]
  simp only [Mass.E,e,add_mul,sum_add_distrib]
  rfl

lemma tail_eq (h : High G) (x q y : P ⊕ Q) :
    (allM m π).E (testScore x q y) = tails m π x q y := pool_E m π h _ (test_ok _ _ _)

end RichCircles.Quant.Tail
end
