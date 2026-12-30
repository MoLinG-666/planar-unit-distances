module

public import RichCircles.GridShift

/-! Construction of the agreement kernel for any integrable random shift. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts
open MeasureTheory
variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
variable {Z : Y → ℝ} (hi : Integrable Z μ)
include hi

lemma smoothUpper (t x : ℝ) :
    smooth μ Z t x ≤ t ∧ smooth μ Z t x ≤ x + ∫ y, Z y ∂μ := by
  constructor
  · have hh := integral_mono (smoothInt hi t x) (integrable_const t) (fun _ => min_le_left _ _)
    simpa [smooth] using hh
  · have hh := integral_mono (smoothInt hi t x) ((integrable_const x).add hi)
      (fun _ => min_le_right _ _)
    erw [integral_add (integrable_const x) hi] at hh
    simpa [smooth] using hh

lemma smoothNear (t x : ℝ) :
    |smooth μ Z t x - min t x| ≤ ∫ y, |Z y| ∂μ := by
  have ha : (fun y => min t (x+Z y)) ≤ (fun y => min t x + |Z y|) := by
    intro i
    rcases le_total t x with h|h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (abs_nonneg _))
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (add_le_add_right (le_abs_self _) _)
  have hb : (fun y => min t x - |Z y|) ≤ (fun y => min t (x+Z y)) := by
    intro i
    exact le_min (by linarith [min_le_left t x,abs_nonneg (Z i)])
      (by linarith [min_le_right t x,neg_abs_le (Z i)])
  have h1 := integral_mono (smoothInt hi t x) ((integrable_const _).add hi.abs) ha
  have h2 := integral_mono ((integrable_const _).sub hi.abs) (smoothInt hi t x) hb
  erw [integral_add (integrable_const _) hi.abs] at h1
  erw [integral_sub (integrable_const _) hi.abs] at h2
  have h0 : (∫ _ : Y, min t x ∂μ) = min t x := by simp
  rw [h0] at h1 h2
  rw [abs_le]
  unfold smooth
  constructor <;> linarith only [h1,h2]

lemma spillInt (h : ℝ) : Integrable (fun y => spill h (Z y)) μ :=
  (integrable_const 0).sup (hi.abs.sub (integrable_const h))

lemma smoothLeft {h t x : ℝ} (hd : t+h ≤ x) :
    t - (∫ y, spill h (Z y) ∂μ) ≤ smooth μ Z t x := by
  have he := integral_mono ((integrable_const t).sub (spillInt hi h)) (smoothInt hi t x)
    (fun i => (show t-spill h (Z i) ≤ min t (x+Z i) by
      unfold spill
      exact le_min (by linarith [le_max_left 0 (|Z i|-h)])
        (by linarith [le_max_right 0 (|Z i|-h),neg_abs_le (Z i)])))
  erw [integral_sub (integrable_const t) (spillInt hi h)] at he
  simpa [smooth] using he

lemma smoothRight {h t x : ℝ} (hd : x+h ≤ t) :
    x + (∫ y, Z y ∂μ) - (∫ y, spill h (Z y) ∂μ) ≤ smooth μ Z t x := by
  have he := integral_mono (((integrable_const x).add hi).sub (spillInt hi h)) (smoothInt hi t x)
    (fun i => (show x+Z i-spill h (Z i) ≤ min t (x+Z i) by
      unfold spill
      exact le_min (by linarith [le_max_right 0 (|Z i|-h),le_abs_self (Z i)])
        (by linarith [le_max_left 0 (|Z i|-h)])))
  erw [integral_sub ((integrable_const x).add hi) (spillInt hi h),
    integral_add (integrable_const x) hi] at he
  simpa [smooth] using he

def smoothKernel (hi : Integrable Z μ) (h : ℝ) : Kernel where
  r := smooth μ Z
  c := smooth μ (fun y => -Z y)
  mean := ∫ y, Z y ∂μ
  width := h
  cost := ∫ y, |Z y| ∂μ
  tail := ∫ y, spill h (Z y) ∂μ
  rn := smoothNear hi
  cn t x := by simpa only [abs_neg] using smoothNear (show Integrable (fun y => -Z y) μ from hi.neg) t x
  ru := smoothUpper hi
  cu t x := by
    simpa only [integral_neg,sub_eq_add_neg] using
      smoothUpper (show Integrable (fun y => -Z y) μ from hi.neg) t x
  left t x ht := by
    have a := smoothLeft hi ht
    have b := smoothLeft (show Integrable (fun y => -Z y) μ from hi.neg) ht
    simp only [spill,abs_neg] at a b ⊢
    linarith only [a,b]
  right t x ht := by
    have a := smoothRight hi ht
    have b := smoothRight (show Integrable (fun y => -Z y) μ from hi.neg) ht
    simp only [spill,abs_neg,integral_neg] at a b ⊢
    linarith only [a,b]

def smoothCharts (hi : Integrable Z μ) (hm : Measurable Z) (h : ℝ) : Charts (smoothKernel hi h) where
  row := shifted hm hi
  col := shifted (show Measurable (fun y => -Z y) from hm.neg) hi.neg

end RichCircles.Cuts
end
