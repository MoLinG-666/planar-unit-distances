module
public import PlaceQuantile

/-! The median formula, the exact quantile endpoints and padding. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Set Filter
open scoped Classical
variable {p : Mass ℝ} {τ : ℝ}

lemma avoid (x : ℝ) : ∀ᵐ s ∂volume, s ≠ x := by
  rw [ae_iff]
  simp

namespace Core
variable (q : Core p τ)

lemma ordered : q.L ≤ q.R := q.lm.trans q.mr

theorem empty_iff : {s | τ ≤ minority p s} = ∅ ↔ q.L = q.m ∧ q.R = q.m := by
  have he : {s | τ ≤ minority p s} = Ico q.L q.R := Set.ext fun s => q.exactSet s
  rw [he, Ico_eq_empty_iff,not_lt]
  constructor
  · intro h
    exact ⟨le_antisymm q.lm (q.mr.trans h),le_antisymm (h.trans q.lm) q.mr⟩
  · rintro ⟨h,g⟩; rw [h,g]

lemma ae_core : ∀ᵐ s ∂volume, s ∈ Icc q.L q.R → τ ≤ minority p s := by
  filter_upwards [avoid q.R] with s hs h
  exact (q.exactSet s).mpr ⟨h.1,lt_of_le_of_ne h.2 hs⟩

lemma outside {h s : ℝ} (hh : 0 ≤ h) (hs : ¬(q.L-h ≤ s ∧ s ≤ q.R+h)) :
    minority p s < τ := by
  apply lt_of_not_ge
  intro ht
  obtain ⟨a,b⟩ := (q.exactSet s).mp ht
  exact hs ⟨by linarith,by linarith⟩

variable (unit : p.total = 1)
include unit in
theorem disagreement (s : ℝ) :
    minority p s = p.E (fun a => ‖delta a q.m s‖) := by
  have h := complement unit s
  rcases lt_or_ge s q.m with a|a
  · have u := mt (q.median s).mp a.not_ge
    rw [minority,min_eq_right (by linarith only [u,h])]
    apply p.cong
    intro x
    unfold delta
    rw [bit_of a]
    rcases lt_or_ge s x with hx|hx
    · rw [bit_of hx,bit_not hx.not_ge]; norm_num
    · rw [bit_not hx.not_gt,bit_of hx]; norm_num
  · have u := (q.median s).mpr a
    rw [minority,min_eq_left (by linarith only [u,h])]
    apply p.cong
    intro x
    rw [delta,bit_not a.not_gt,sub_zero,Real.norm_eq_abs,abs_of_nonneg (bit_nn _)]

include q unit in
theorem integrable : Integrable (minority p) := by
  rw [funext (q.disagreement unit)]
  exact p.integrable (fun a s => ‖delta a q.m s‖) fun a => (stepIntegral a q.m).1.norm

include q unit in
theorem square : Integrable (fun s => minority p s ^ 2) := by
  have h := q.integrable unit
  simp only [pow_two]
  exact h.bdd_mul (c := 1/2) h.aestronglyMeasurable
    (Eventually.of_forall fun s => by rw [Real.norm_eq_abs,abs_of_nonneg (minority0 _ _)]; exact minorityHalf unit s)

include unit in
theorem deviation : (∫ s, minority p s) = p.E (fun a => |a-q.m|) := by
  simp_rw [q.disagreement unit]
  rw [p.integral (fun a s => ‖delta a q.m s‖) (fun a => (stepIntegral a q.m).1.norm)]
  exact p.cong fun a => absStep a q.m

include unit in
theorem length : τ * (q.R-q.L) ≤ ∫ s, minority p s := by
  rw [← segLen _ _ q.ordered,← integral_const_mul]
  apply integral_mono_ae ((segInt q.L q.R).const_mul _) (q.integrable unit)
  filter_upwards [q.ae_core] with s hs
  by_cases hm : s ∈ Icc q.L q.R
  · rw [segIn hm.1 hm.2,mul_one]; exact hs hm
  · rw [segment,indicator_of_notMem hm,mul_zero]; exact minority0 _ _
end Core
end RichCircles.Cuts.Arithmetic
end
