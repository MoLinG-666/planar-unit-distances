module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Two implications in the proof of (A), pages 9–10. -/
@[expose] public section
namespace RichCircles
open MeasureTheory Filter Topology Finset
noncomputable section

/-- Here L is the path expectation of the mass in the tent, and
B is the maximum of the expected tent. No normalization of weights is used. -/
theorem weightedTent {V : Type*} (places : Finset V) (w L S B : V → ℝ)
    (hw : ∀ v ∈ places, 0 ≤ w v) (hs : ∀ v ∈ places, 0 ≤ S v)
    (hb : ∀ v ∈ places, 0 ≤ B v)
    (localBound : ∀ v ∈ places, L v ^ 2 ≤ 2 * S v * B v) :
    (∑ v ∈ places, w v * L v) ^ 2 ≤
      2 * (∑ v ∈ places, w v * S v) * (∑ v ∈ places, w v * B v) := by
  rw [mul_sum places (fun v => w v * S v) 2]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun v hv => mul_nonneg (by norm_num) (mul_nonneg (hw v hv) (hs v hv))
  · exact fun v hv => mul_nonneg (hw v hv) (hb v hv)
  · intro v hv
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (localBound v hv) (sq_nonneg (w v))).trans ?_
    exact le_of_eq (by ring)

/-- In this lemma Z is extended by zero off the central region. The quantity
η can be taken to be δ + τ if C ≥ 1. The hypotheses allow infinite measure. -/
theorem integrateMinority {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f Z ι : Ω → ℝ) (C η : ℝ)
    (hf : Integrable f μ) (hf₂ : Integrable (fun x => f x ^ 2) μ)
    (hz : Integrable (fun x => f x * Z x) μ)
    (hi : Integrable (fun x => f x * ι x) μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hp : ∀ᵐ x ∂μ, f x ≤ C * (Z x + ι x + η)) :
    (∫ x, f x ^ 2 ∂μ) ≤ C * ((∫ x, f x * Z x ∂μ) +
      (∫ x, f x * ι x ∂μ) + η * (∫ x, f x ∂μ)) := by
  have hzi : Integrable (fun x => f x * Z x + f x * ι x) μ := hz.add hi
  have hr : Integrable (fun x => C * (f x * Z x + f x * ι x + η * f x)) μ :=
    (hzi.add (hf.const_mul η)).const_mul C
  have point : ∀ᵐ x ∂μ, f x ^ 2 ≤ C * (f x * Z x + f x * ι x + η * f x) := by
    filter_upwards [hn, hp] with x hx hpx
    nlinarith only [mul_le_mul_of_nonneg_left hpx hx]
  have h := integral_mono_ae hf₂ hr point
  rw [integral_const_mul, integral_add hzi (hf.const_mul η),
    integral_add hz hi, integral_const_mul] at h
  exact h

/-- Last limiting step in (A). F is the integral of f², D is the integral
of f Z, and M is a fixed upper bound on the integral of f ι.
This formulation permits a different measure space at every n. -/
theorem minorityLimit (S F D η : ℕ → ℝ) (C M : ℝ)
    (growth : Tendsto S atTop atTop)
    (doubleAgree : Tendsto (fun n => D n / S n) atTop (𝓝 0))
    (small : Tendsto η atTop (𝓝 0))
    (bound : ∀ᶠ n in atTop, 0 ≤ F n ∧ F n ≤ C * (D n + M + η n * S n)) :
    Tendsto (fun n => F n / S n) atTop (𝓝 0) := by
  have hm : Tendsto (fun n => M / S n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop growth
  have hu : Tendsto (fun n => C * (D n / S n + M / S n + η n)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using ((doubleAgree.add hm).add small).const_mul C
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [bound, growth.eventually_gt_atTop 0] with n hn hs
    exact div_nonneg hn.1 hs.le
  · filter_upwards [bound, growth.eventually_gt_atTop 0] with n hn hs
    have hh := div_le_div_of_nonneg_right hn.2 hs.le
    rwa [mul_div_assoc, add_div, add_div, mul_div_cancel_right₀ _ hs.ne'] at hh

end
end RichCircles
