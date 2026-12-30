module
public import GridPatterns
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Exact collision probabilities for the floor-based cells from GridPatterns.
The offset has independent coordinates in (0,1], a fundamental domain.
The choice of the half-open representative affects no probability. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Squares
open MeasureTheory Set Function GridPatterns
open scoped Classical

def unitLaw : Measure ℝ := volume.restrict (Ioc 0 1)
instance unitProb : IsProbabilityMeasure unitLaw where
  measure_univ := by simp [unitLaw,Real.volume_Ioc]

def turn : Measure ℝ := (ENNReal.ofReal (2*Real.pi))⁻¹ •
    (volume.restrict (Ioc 0 (2*Real.pi)))
instance turnProb : IsProbabilityMeasure turn where
  measure_univ := by
    rw [turn,smul_apply,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
        smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top

abbrev Shift := ℝ × ℝ
abbrev Frame := ℝ × Shift
abbrev translations := unitLaw.prod unitLaw
abbrev frames := turn.prod translations

def offset (p : Shift) : ℂ := ⟨p.1,p.2⟩

lemma offsetMeas : Measurable offset := by
  have e : offset = fun p : Shift => (p.1 : ℂ) + (p.2 : ℂ)*Complex.I := by
    funext p; apply Complex.ext <;> simp [offset]
  rw [e]
  exact measurable_fst.complex_ofReal.add (measurable_snd.complex_ofReal.mul_const _)

lemma probBit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {p : Ω → Prop} (hp : MeasurableSet {x | p x}) :
    (∫ x, bit (p x) ∂μ) = μ.real {x | p x} := by
  have eq : (fun x => bit (p x)) = {x | p x}.indicator (1 : Ω → ℝ) := by
    funext x; by_cases h : p x <;> simp [bit,Set.indicator,h]
  rw [eq,integral_indicator_one hp]

lemma bitInt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {p : Ω → Prop} (hp : MeasurableSet {x | p x}) :
    Integrable (fun x => bit (p x)) μ :=
  Integrable.of_bound (Measurable.ite hp measurable_const measurable_const).aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (bit_nn _)]; exact bit_le _)

lemma bitAnd (p q : Prop) : bit (p ∧ q) = bit p * bit q := by
  by_cases h : p <;> simp [bit,h]

lemma periodShift {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (h : Periodic f T) (a : ℝ) :
    (∫ x in Ioc (0:ℝ) T, f (a+x)) = ∫ x in Ioc (0:ℝ) T, f x := by
  rw [← intervalIntegral.integral_of_le hT,← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_add_left,add_zero]
  simpa only [zero_add] using h.intervalIntegral_add_eq a 0

lemma turnShift {f : ℝ → ℝ} (h : Periodic f (2*Real.pi)) (a : ℝ) :
    (∫ x, f (a+x) ∂turn) = ∫ x, f x ∂turn := by
  rw [turn,integral_smul_measure,integral_smul_measure,periodShift (by positivity) h]

def side (t : ℝ) := max (1-t) 0

lemma fromOrigin (d : ℝ) (hd : 0 ≤ d) :
    (∫ t, bit (⌊t⌋ = ⌊t+d⌋) ∂unitLaw) = side d := by
  rw [unitLaw,← integral_Ico_eq_integral_Ioc]
  have e : (fun t => bit (⌊t⌋ = ⌊t+d⌋)) =ᵐ[volume.restrict (Ico (0:ℝ) 1)]
      (Ico (0:ℝ) (1-d)).indicator (fun _ => (1:ℝ)) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ico (a := (0:ℝ)) (b := 1))] with t ht
    have h : ⌊t⌋ = ⌊t+d⌋ ↔ t ∈ Ico (0:ℝ) (1-d) := by
      rw [Int.floor_eq_zero_iff.mpr ht,eq_comm,Int.floor_eq_zero_iff]
      simp only [mem_Ico,ht.1,add_nonneg ht.1 hd,true_and,lt_sub_iff_add_lt]
    by_cases k : t ∈ Ico (0:ℝ) (1-d) <;> simp [bit,h,k]
  rw [integral_congr_ae e,integral_indicator_const _ measurableSet_Ico,
      measureReal_restrict_apply measurableSet_Ico,inter_eq_self_of_subset_left
        (Ico_subset_Ico_right (show 1-d ≤ 1 by linarith)), Real.volume_real_Ico]
  simp [side]

lemma orderedAxis (x y : ℝ) (h : x ≤ y) :
    (∫ t, bit (⌊x+t⌋ = ⌊y+t⌋) ∂unitLaw) = side (y-x) := by
  let f (t : ℝ) := bit (⌊t⌋ = ⌊t+(y-x)⌋)
  have per : Periodic f 1 := by
    intro t
    unfold f
    rw [show t+1+(y-x) = (t+(y-x))+1 by ring,Int.floor_add_one,Int.floor_add_one,
      add_left_inj]
  have e (t : ℝ) : bit (⌊x+t⌋ = ⌊y+t⌋) = f (x+t) := by
    unfold f; rw [show x+t+(y-x) = y+t by ring]
  simp_rw [e]
  exact (periodShift zero_le_one per x).trans (fromOrigin (y-x) (sub_nonneg.mpr h))

theorem axis (x y : ℝ) :
    (∫ t, bit (⌊x+t⌋ = ⌊y+t⌋) ∂unitLaw) = side |x-y| := by
  rcases le_total x y with h|h
  · rw [orderedAxis x y h,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  · simp_rw [eq_comm (a := ⌊x+_⌋)]
    rw [orderedAxis y x h,abs_of_nonneg (sub_nonneg.mpr h)]

variable {V : Type*}
/-- Conditional on any fixed complex multiplier, with no genericity
assumptions on the points, including coincidences and cell boundaries. -/
theorem translated (z : V → ℂ) (m : ℂ) (x y : V) :
    (∫ p, bit (square z m (offset p) x = square z m (offset p) y) ∂translations) =
    side |(m * (z x - z y)).re| * side |(m * (z x - z y)).im| := by
  simp only [square,Prod.mk.injEq,Complex.add_re,Complex.add_im,offset,bitAnd,
    mul_sub,Complex.sub_re,Complex.sub_im]
  rw [integral_prod_mul (fun t => bit (⌊(m*z x).re+t⌋ = ⌊(m*z y).re+t⌋))
    (fun t => bit (⌊(m*z x).im+t⌋ = ⌊(m*z y).im+t⌋)),axis,axis]

end RichCircles.Cuts.Squares
end
