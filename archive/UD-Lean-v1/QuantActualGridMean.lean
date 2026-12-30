module
public import QuantDiscActual
public import QuantNumMinority

/-! Averaging tests of the two grids and the incidence bits, first over
  the pattern laws and then over the padded windows and normalized places. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.ActualGrid
open Cuts Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge Walk
open Finset MeasureTheory NumberField Disc
open scoped Classical
set_option maxHeartbeats 800000

private lemma measE {I : Type} [Fintype I] (p : ℝ → Mass I)
    (hp : ∀ f, Measurable fun s => (p s).E f)
    (g : ℝ → I → ℝ) (hg : ∀ i, Measurable fun s => g s i) :
    Measurable fun s => (p s).E (g s) := by
  have he (s : ℝ) : (p s).E (g s) =
      ∑ j, (p s).E (fun i => bit (i = j)) * g s j := by
    unfold Mass.E
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single_of_mem i (mem_univ _) (by
      intro j _ h
      simp only [bit_not (Ne.symm h),mul_zero,zero_mul]), bit_of rfl,mul_one]
  simp_rw [he]
  exact Finset.measurable_fun_sum _ fun j _ => (hp _).mul (hg j)

variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P] [Field K] [NumberField K]
variable {G : Graph P Q} (l : Layout G K) (π : Partition Q) (v : Index K)

abbrev Test (P Q : Type) := Joint (P ⊕ Q) → (P × Q → Bool) → ℝ
def bits (s : ℝ) (e : P × Q) := decide (l.Y π v s e)
def event (b : P × Q → Bool) (e : P × Q) := b e = true
lemma bit_event (s : ℝ) : event (bits l π v s) = l.Y π v s := by
  funext e; simp [event,bits]

lemma meas_bits : Measurable (bits l π v) := by
  apply Measurable.of_eval
  intro e
  apply measurable_to_bool
  have ht : (fun s => bits l π v s e) ⁻¹' {true} = Set.Iio ((l.sampler π).order v e) := by
    ext s; change event (bits l π v s) e ↔ _; rw [bit_event]; rfl
  rw [ht]; exact measurableSet_Iio

def avg (F : Test P Q) (s : ℝ) :=
  (gridsAt v l.Z l.U s).E (fun t => F t (bits l π v s))

lemma avg_meas (F : Test P Q) : Measurable (avg l π v F) := by
  unfold avg gridsAt
  simp only [parE]
  apply measE (patterns v l.Z) (patterns_meas v l.Z)
  intro r
  apply measE (fun s => patterns v l.U (-s))
  · intro f; exact (patterns_meas v l.U f).comp measurable_id.neg
  intro c
  exact (measurable_of_countable (F (r,c))).comp (meas_bits l π v)

lemma finiteWindow : volume (fullWindow l π v) ≠ ⊤ := by
  cases v <;> simp only [fullWindow,paddedWindow,Real.volume_Icc] <;> exact ENNReal.ofReal_ne_top

lemma measWindow : MeasurableSet (fullWindow l π v) := by
  cases v <;> exact measurableSet_Icc

lemma avg_int (F : Test P Q) : IntegrableOn (avg l π v F) (fullWindow l π v) := by
  obtain ⟨a,_,ha⟩ := exists_max_image univ
    (fun i : Joint (P ⊕ Q) × (P × Q → Bool) => |F i.1 i.2|) univ_nonempty
  have hi : IntegrableOn (fun _ => |F a.1 a.2|) (fullWindow l π v) :=
    integrableOn_const (finiteWindow l π v)
  apply hi.mono' (avg_meas l π v F).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro s
  rw [Real.norm_eq_abs,abs_le]
  let m := gridsAt v l.Z l.U s
  let b := bits l π v s
  have hu : m.total = 1 := gridOne _ _ _ _
  have h (t : Joint (P ⊕ Q)) : |F t b| ≤ |F a.1 a.2| := ha (t,b) (mem_univ _)
  constructor
  · have h' := m.mono (f := fun _ => -|F a.1 a.2|) (g := fun t => F t b)
      fun t => (abs_le.mp (h t)).1
    rw [Mass.const,hu,mul_one] at h'
    exact h'
  have h' := m.mono (f := fun t => F t b) (g := fun _ => |F a.1 a.2|)
    fun t => (abs_le.mp (h t)).2
  rw [Mass.const,hu,mul_one] at h'
  exact h'

def total (F : Test P Q) := (weights (l.sampler π).primes).E fun v =>
  ∫ s in fullWindow l π v, avg l π v F s

lemma total_mono {F H : Test P Q} (h : ∀ t b, F t b ≤ H t b) :
    total l π F ≤ total l π H :=
  Mass.mono _ fun v => setIntegral_mono (avg_int l π v F) (avg_int l π v H)
    (fun _ => Mass.mono _ fun _ => h _ _)

lemma total_add (F H : Test P Q) :
    total l π (fun t b => F t b + H t b) = total l π F + total l π H := by
  unfold total
  rw [←Mass.add]
  apply Mass.cong
  intro u
  rw [←integral_add (avg_int l π u F) (avg_int l π u H)]
  simp only [avg,Mass.add]

lemma total_mul (k : ℝ) (F : Test P Q) :
    total l π (fun t b => k * F t b) = k * total l π F := by
  simp only [total,avg,Mass.mul,integral_const_mul]

def S := (weights (l.sampler π).primes).E fun v => ∫ s, (l.sampler π).fraction v s
def SR := (weights (l.sampler π).primes).E fun v =>
  ∫ s in (fullWindow l π v)ᶜ, (l.sampler π).fraction v s

lemma fraction_int : Integrable ((l.sampler π).fraction v) := by
  have h := (l.sampler π).ord_one v
  exact (coreExists h (τ := tau) (by norm_num [tau]) (by norm_num [tau])).some.integrable h

lemma central_le {F : Test P Q} (h : ∀ u s t,
    (l.sampler π).fraction u s ≤ F t (bits l π u s)) :
    S l π - SR l π ≤ total l π F := by
  unfold S SR total
  rw [←Mass.sub]
  apply Mass.mono
  intro u
  rw [←integral_add_compl (measWindow l π u) (fraction_int l π u),add_sub_cancel_right]
  apply setIntegral_mono (fraction_int l π u).integrableOn (avg_int l π u F)
  intro s
  have hh := (gridsAt u l.Z l.U s).mono (f := fun _ => (l.sampler π).fraction u s)
    (g := fun t => F t (bits l π u s)) (h u s)
  rw [Mass.const,gridOne,mul_one] at hh
  exact hh

end RichCircles.Quant.ActualGrid
end
