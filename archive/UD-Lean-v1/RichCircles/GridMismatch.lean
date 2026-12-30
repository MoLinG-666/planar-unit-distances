module

public import RichCircles.GridSmooth

/-! The integral of the single-coordinate mismatch is the first absolute
moment. Outside a padded interval only the excess over the padding is paid. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts
open MeasureTheory Set
open scoped Classical

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
variable {Z : Y → ℝ} (hm : Measurable Z) (hi : Integrable Z μ)

def mismatch (μ : Measure Y) (Z : Y → ℝ) (a s : ℝ) :=
  ∫ y, ‖delta (a+Z y) a s‖ ∂μ

def clipShift (h x : ℝ) := min h (max (-h) x)

lemma excess {h : ℝ} (hh : 0 ≤ h) (x : ℝ) : |x - clipShift h x| = spill h x := by
  unfold clipShift spill
  by_cases a : h ≤ x
  · rw [min_eq_left (le_max_of_le_right a),abs_of_nonneg (sub_nonneg.mpr a),
      abs_of_nonneg (hh.trans a),max_eq_right (sub_nonneg.mpr a)]
  by_cases b : x ≤ -h
  · rw [max_eq_left b,min_eq_right (by linarith),abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith),max_eq_right (by linarith)]
    ring
  rw [max_eq_right (le_of_not_ge b),min_eq_right (le_of_not_ge a),sub_self,abs_zero,
    max_eq_left (sub_nonpos.mpr (abs_le.mpr ⟨le_of_not_ge b,le_of_not_ge a⟩))]

include hm hi in
lemma mismatchFull (a : ℝ) : Integrable (mismatch μ Z a) ∧
    (∫ s, mismatch μ Z a s) = ∫ y, |Z y| ∂μ := by
  have hh : Integrable (Function.uncurry (fun y s => ‖delta (a+Z y) a s‖)) (μ.prod volume) :=
    (slab (measurable_const.add hm) measurable_const
      (((integrable_const a).add hi).sub (integrable_const a))).norm
  refine ⟨hh.integral_prod_right,?_⟩
  unfold mismatch
  rw [← integral_integral_swap hh]
  simp_rw [absStep,add_sub_cancel_left]

include hm hi in
lemma mismatchTail {h L R a : ℝ} (hh : 0 ≤ h) (hl : L+h ≤ a) (hr : a+h ≤ R) :
    (∫ s, (Icc L R)ᶜ.indicator (mismatch μ Z a) s) ≤ ∫ y, spill h (Z y) ∂μ := by
  let T := (Icc L R)ᶜ
  let W := fun y => a + clipShift h (Z y)
  let F := fun y s => ‖delta (a+Z y) (W y) s‖
  have wm : Measurable W := measurable_const.add (measurable_const.inf (measurable_const.sup hm))
  have wi : Integrable W μ := (integrable_const a).add
    ((integrable_const h).inf ((integrable_const (-h)).sup hi))
  have hF : Integrable (Function.uncurry F) (μ.prod volume) :=
    (slab (measurable_const.add hm) wm (((integrable_const a).add hi).sub wi)).norm
  have he : T.indicator (mismatch μ Z a) ≤ (fun s => ∫ y, F y s ∂μ) := by
    intro s
    by_cases w : s ∈ T
    · rw [indicator_of_mem w]
      apply le_of_eq
      apply integral_congr_ae
      apply ae_of_all
      intro y
      have hw : L ≤ W y ∧ W y ≤ R := by
        unfold W clipShift
        refine ⟨?_,by linarith [min_le_left h (max (-h) (Z y))]⟩
        have h1 : -h ≤ min h (max (-h) (Z y)) := le_min (by linarith) (le_max_left _ _)
        linarith
      have e : s < a ↔ s < W y := by
        change ¬(L ≤ s ∧ s ≤ R) at w
        constructor <;> intro k <;> by_contra! p <;> exact w ⟨by linarith, by linarith⟩
      simp only [F,delta,e]
    · rw [indicator_of_notMem w]
      exact integral_nonneg (fun _ => norm_nonneg _)
  have he' := integral_mono ((mismatchFull hm hi a).1.indicator measurableSet_Icc.compl)
    hF.integral_prod_right he
  refine he'.trans_eq ?_
  change (∫ s, ∫ y, F y s ∂μ) = _
  rw [← integral_integral_swap hF]
  simp only [F,W,absStep,add_sub_add_left_eq_sub,excess hh]

end RichCircles.Cuts
end
