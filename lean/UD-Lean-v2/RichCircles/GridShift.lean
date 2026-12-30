module

public import RichCircles.GridPrimitive
public import Mathlib.MeasureTheory.Integral.Prod

/-! Lebesgue integration of random translates of the threshold. In particular
the displacement law need not be discrete or symmetric. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts
open MeasureTheory Set
open scoped Classical

lemma absStep (a b : ℝ) : (∫ s, ‖delta a b s‖) = |a-b| := by
  have pos (x y : ℝ) (h : y ≤ x) (s : ℝ) : 0 ≤ delta x y s := by
    rw [stepPositive h]
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  rcases le_total b a with h|h
  · simp_rw [Real.norm_eq_abs,abs_of_nonneg (pos a b h _)]
    rw [(stepIntegral _ _).2,abs_of_nonneg (sub_nonneg.mpr h)]
  · have eq (s : ℝ) : delta a b s = -delta b a s := by unfold delta; ring
    simp_rw [eq,norm_neg,Real.norm_eq_abs,abs_of_nonneg (pos b a h _)]
    rw [(stepIntegral _ _).2,abs_of_nonpos (sub_nonpos.mpr h)]; ring

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma slab {a b : Y → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hi : Integrable (fun y => a y - b y) μ) :
    Integrable (Function.uncurry (fun y => delta (a y) (b y))) (μ.prod volume) := by
  have hm (f : Y → ℝ) (hf : Measurable f) :
      Measurable fun z : Y × ℝ => bit (z.2 < f z.1) := by
    have hh := measurableSet_lt (measurable_snd (α := Y) (β := ℝ)) (hf.comp measurable_fst)
    convert (measurable_const (a := (1:ℝ))).indicator hh using 1
    funext z
    by_cases h : z.2 < f z.1 <;> simp [bit,Set.indicator,h]
  apply (integrable_prod_iff ((hm a ha).sub (hm b hb)).aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun y => (stepIntegral (a y) (b y)).1,?_⟩
  change Integrable (fun y => ∫ s, ‖delta (a y) (b y) s‖) μ
  simp_rw [absStep]
  exact hi.abs

def smooth (μ : Measure Y) (Z : Y → ℝ) (t a : ℝ) :=
  ∫ y, min t (a+Z y) ∂μ

lemma smoothInt {Z : Y → ℝ} (hi : Integrable Z μ) (t a : ℝ) :
    Integrable (fun y => min t (a+Z y)) μ :=
  (integrable_const t).inf ((integrable_const a).add hi)

lemma shiftedSlab {Z : Y → ℝ} (hm : Measurable Z) (hi : Integrable Z μ) (a : ℝ) :
    Integrable (Function.uncurry (fun y => delta (a+Z y) (Z y))) (μ.prod volume) :=
  slab (measurable_const.add hm) hm (((integrable_const a).add hi).sub hi)

def shifted {Z : Y → ℝ} (hm : Measurable Z) (hi : Integrable Z μ) :
    Primitive (smooth μ Z) where
  test a s := ∫ y, delta (a+Z y) (Z y) s ∂μ
  int a := (shiftedSlab hm hi a).integral_prod_right
  full a := by
    rw [← integral_integral_swap (shiftedSlab hm hi a)]
    simp_rw [(stepIntegral _ _).2,add_sub_cancel_right]
    simp
  cut t a := by
    have h : Integrable (Function.uncurry (fun y => below t (delta (a+Z y) (Z y))))
        (μ.prod volume) := by
      have hh := (shiftedSlab hm hi a).indicator (measurable_snd measurableSet_Iio :
        MeasurableSet {z : Y × ℝ | z.2 < t})
      convert hh using 1
      funext z
      by_cases h : z.2 < t <;> simp [Function.uncurry,below,Set.indicator,h]
    have eq (s : ℝ) : below t (fun s => ∫ y, delta (a+Z y) (Z y) s ∂μ) s =
        ∫ y, below t (delta (a+Z y) (Z y)) s ∂μ := by
      by_cases h : s < t <;> simp [below,h]
    simp_rw [eq]
    rw [← integral_integral_swap h]
    simp_rw [belowDelta,(stepIntegral _ _).2]
    have hh := smoothInt hi t 0
    simp only [zero_add] at hh
    rw [integral_sub (smoothInt hi t a) hh]
    simp only [smooth,zero_add]

end RichCircles.Cuts
end
