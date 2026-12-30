module
public import SquareShift
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Layercake

/-! The probability and integrated tail bounds have the same coefficient.
First prove integrability by the nonnegative layer formula. This avoids
assuming a finite moment when applying the real-valued tail integral. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Squares
open MeasureTheory Set Real
open scoped Classical

def tail (h : ℝ) := √2 / 4 * exp (-h)
lemma tail0 (h : ℝ) : 0 ≤ tail h := by unfold tail; positivity

lemma sideProd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 - (a+b) ≤ side a * side b := by
  have h : side b ≤ 1 := max_le (sub_le_self 1 hb) zero_le_one
  have k : (1-a)*side b ≤ side a * side b :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (le_max_right _ _)
  linarith only [k,mul_le_of_le_one_right ha h,show 1-b ≤ side b from le_max_left _ _]

lemma directionSum (θ : ℝ) : |cos θ| + |sin θ| ≤ √2 := by
  apply Real.le_sqrt_of_sq_le
  nlinarith only [directionSq θ,sq_nonneg (|cos θ| - |sin θ|)]

lemma uniformAngle (r θ : ℝ) : 1 - tail r ≤ profile (-r) θ := by
  apply le_trans _ (sideProd (factor0 (-r) (cos θ)) (factor0 (-r) (sin θ)))
  unfold factor tail
  linarith only [mul_le_mul_of_nonneg_left (directionSum θ) (exp_pos (-r)).le]

/-- The estimate holds even for the closed lower tail and for every real r. -/
theorem lowerTail (r : ℝ) :
    frames.real {ω | X ω ≤ -r} ≤ √2 / 4 * exp (-r) := by
  rw [cdf]
  have h := integral_mono (integrable_const (μ := turn) (1-tail r)) (profileInt (-r))
    (uniformAngle r)
  rw [integral_const,probReal_univ,one_smul] at h
  unfold survival
  change 1 - _ ≤ tail r
  linarith only [h]

theorem strictLowerTail (r : ℝ) :
    frames.real {ω | X ω < -r} ≤ √2 / 4 * exp (-r) :=
  (measureReal_mono (s₂ := {ω | X ω ≤ -r}) (s₁ := {ω | X ω < -r}) (fun ω h => (show X ω < -r from h).le)).trans (lowerTail r)

lemma spillProb {h t : ℝ} (hh : cutoff ≤ h) (ht : 0 ≤ t) :
    frames.real {ω | t < spill h (X ω)} ≤ tail h * exp (-t) := by
  have ae : {ω | t < spill h (X ω)} =ᵐ[frames] {ω | X ω < -(h+t)} := by
    filter_upwards [upper] with ω hu
    change X ω ≤ cutoff at hu
    change t < max 0 (|X ω|-h) ↔ X ω < -(h+t)
    rw [lt_max_iff,or_iff_right (not_lt.mpr ht),lt_sub_iff_add_lt,lt_abs]
    constructor
    · rintro (a|a) <;> linarith
    · intro e; right; linarith
  rw [measureReal_congr ae]
  apply le_trans (strictLowerTail (h+t))
  unfold tail
  rw [neg_add,exp_add,mul_assoc]

lemma spillMeas (h : ℝ) : Measurable (fun ω => spill h (X ω)) := by
  have h1 : Measurable (fun ω => |X ω|) := continuous_abs.measurable.comp measX
  exact measurable_const.sup (h1.sub measurable_const)

lemma spillNN (h : ℝ) : 0 ≤ᵐ[frames] fun ω => spill h (X ω) :=
  ae_of_all _ (fun _ => le_max_left _ _)

lemma spillIntegrable {h : ℝ} (hh : cutoff ≤ h) :
    Integrable (fun ω => spill h (X ω)) frames := by
  refine ⟨(spillMeas h).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (spillNN h)).mpr ?_⟩
  rw [lintegral_eq_lintegral_meas_lt frames (spillNN h) (spillMeas h).aemeasurable]
  have hi : Integrable (fun t => tail h * exp (-t)) (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_neg_Ioi 0).const_mul _
  have ht : (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (tail h * exp (-t))) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun t => mul_nonneg (tail0 h)
      (exp_pos (-t)).le))).mp hi.hasFiniteIntegral
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) ht
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
  have hle := ENNReal.ofReal_le_ofReal (spillProb hh (le_of_lt ht'))
  rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hle

/-- The integrated error beyond padding h. -/
theorem spillBound {h : ℝ} (hh : cutoff ≤ h) :
    (∫ ω, spill h (X ω) ∂frames) ≤ √2 / 4 * exp (-h) := by
  rw [(spillIntegrable hh).integral_eq_integral_meas_lt (spillNN h)]
  have hi : Integrable (fun t => tail h * exp (-t)) (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_neg_Ioi 0).const_mul _
  apply le_trans (b := ∫ t : ℝ in Ioi 0, tail h * exp (-t))
  · refine integral_mono_of_nonneg (ae_of_all _ (fun _ => measureReal_nonneg)) hi ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact spillProb hh (le_of_lt ht)
  rw [integral_const_mul,integral_exp_neg_Ioi_zero,mul_one]
  exact le_rfl

lemma envelope (ω : Frame) : |X ω| ≤ cutoff + spill cutoff (X ω) := by
  unfold spill
  linarith only [le_max_right 0 (|X ω|-cutoff)]

theorem integrableX : Integrable X frames := by
  apply ((integrable_const cutoff).add (spillIntegrable le_rfl)).mono'
    measX.aestronglyMeasurable
  exact ae_of_all _ (fun ω => by rw [Real.norm_eq_abs]; exact envelope ω)

theorem firstMoment : (∫ ω, |X ω| ∂frames) ≤ log (4 * √2) + 1/16 := by
  have h := integral_mono integrableX.abs
    ((integrable_const cutoff).add (spillIntegrable (h := cutoff) le_rfl)) envelope
  erw [integral_add (integrable_const _) (spillIntegrable le_rfl), integral_const,
    probReal_univ,one_smul] at h
  apply h.trans
  apply add_le_add le_rfl
  apply (spillBound le_rfl).trans
  unfold cutoff
  rw [exp_neg,exp_log (by positivity)]
  have h2 : √2 ≠ 0 := by positivity
  field_simp
  norm_num

theorem logPadding {τ : ℝ} (hp : 0 < τ) (ht : τ ≤ 1/(4*√2)) :
    cutoff ≤ log (1/τ) ∧ (∫ ω, spill (log (1/τ)) (X ω) ∂frames) ≤ √2 / 4 * τ := by
  have h : cutoff ≤ log (1/τ) := by
    apply log_le_log (by positivity)
    rw [le_div_iff₀ hp,mul_comm]
    exact (le_div_iff₀ (by positivity : (0:ℝ) < 4*√2)).mp ht
  refine ⟨h,(spillBound h).trans_eq ?_⟩
  rw [exp_neg,exp_log (one_div_pos.mpr hp),one_div,inv_inv]

end RichCircles.Cuts.Squares
end
