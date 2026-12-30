module
public import SquareTranslation

/-! Average over one full turn. The relative angle is obtained from the
actual difference of the complex coordinates, so no direction is excluded. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Squares
open MeasureTheory Set Function GridPatterns Real
open scoped Classical

def factor (t a : ℝ) := exp t / 4 * |a|
def profile (t θ : ℝ) := side (factor t (cos θ)) * side (factor t (sin θ))
def survival (t : ℝ) := ∫ θ, profile t θ ∂turn

lemma profilePer (t : ℝ) : Periodic (profile t) (2*Real.pi) := by
  intro θ
  simp only [profile,cos_periodic θ,sin_periodic θ]

lemma factor0 (t a : ℝ) : 0 ≤ factor t a := by unfold factor; positivity

lemma profileInt (t : ℝ) : Integrable (profile t) turn := by
  have hc : Continuous (profile t) := by unfold profile side factor; fun_prop
  have bound (a : ℝ) : side (factor t a) ≤ 1 :=
    max_le (sub_le_self _ (factor0 t a)) zero_le_one
  apply Integrable.of_bound hc.aestronglyMeasurable 1
  apply ae_of_all
  intro θ
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ profile t θ from
    mul_nonneg (le_max_right _ _) (le_max_right _ _))]
  exact (mul_le_mul (bound _) (bound _) (le_max_right _ _) zero_le_one).trans_eq (one_mul _)

lemma rotated (s θ : ℝ) (z : ℂ) :
    scale s θ * z = (((exp s / 4 * ‖z‖ : ℝ) : ℂ)) *
      Complex.exp (((z.arg + θ : ℝ) : ℂ) * Complex.I) := by
  unfold scale
  rw [Complex.ofReal_mul,Complex.ofReal_add,add_mul,Complex.exp_add]
  calc
    _ = ((exp s / 4 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) *
          ((‖z‖ : ℂ) * Complex.exp (z.arg * Complex.I)) := by
            rw [Complex.norm_mul_exp_arg_mul_I]
    _ = _ := by ring

variable {V : Type*}

def hits (z : V → ℂ) (s : ℝ) (x y : V) (ω : Frame) :=
    square z (scale s ω.1) (offset ω.2) x = square z (scale s ω.1) (offset ω.2) y

lemma hitsMeas (z : V → ℂ) (s : ℝ) (x y : V) : MeasurableSet {ω | hits z s x y ω} := by
  have h (i : V) : Measurable (fun ω : Frame => square z (scale s ω.1) (offset ω.2) i) :=
    squareMeasurable z (scaleMeasurable measurable_const measurable_fst)
      (offsetMeas.comp measurable_snd) i
  exact measurableSet_eq_fun (h x) (h y)

def probability (z : V → ℂ) (s : ℝ) (x y : V) := frames.real {ω | hits z s x y ω}

/-- Uniform translation conditional on a specified angle. -/
theorem fixedAngle (z : V → ℂ) (s θ : ℝ) (x y : V) :
    (∫ p, bit (hits z s x y (θ,p)) ∂translations) =
    let d := exp s / 4 * ‖z x - z y‖
    let a := (z x - z y).arg + θ
    side (d * |cos a|) * side (d * |sin a|) := by
  have h : 0 ≤ exp s / 4 * ‖z x - z y‖ := by positivity
  simp only [hits]
  rw [translated,rotated]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,add_zero,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
    abs_mul,abs_of_nonneg h]

/-- The exact law of a pair with order u at any real level s. -/
theorem collision (z : V → ℂ) (s u : ℝ) (x y : V)
    (hd : ‖z x - z y‖ = exp (-u)) :
    probability z s x y = survival (s-u) := by
  have e (θ : ℝ) : (∫ p, bit (hits z s x y (θ,p)) ∂translations) =
      profile (s-u) ((z x-z y).arg + θ) := by
    rw [fixedAngle]
    have he : exp s / 4 * ‖z x - z y‖ = exp (s-u)/4 := by
      rw [hd,sub_eq_add_neg,exp_add]; ring
    simp only [profile,factor,he]
  rw [probability,← probBit frames (hitsMeas z s x y),
      integral_prod _ (bitInt frames (hitsMeas z s x y))]
  simp_rw [e]
  exact turnShift (profilePer _) _

theorem collisionLog (z : V → ℂ) (s : ℝ) (x y : V) (hne : z x ≠ z y) :
    probability z s x y = survival (s + log ‖z x - z y‖) := by
  simpa only [sub_neg_eq_add] using collision z s (-log ‖z x-z y‖) x y
    (by rw [neg_neg,exp_log (norm_pos_iff.mpr (sub_ne_zero.mpr hne))])

theorem coincident (z : V → ℂ) (s : ℝ) (x y : V) (he : z x = z y) :
    probability z s x y = 1 := by
  have eq : {ω | hits z s x y ω} = univ := by ext; simp [hits,square,he]
  rw [probability,eq,probReal_univ]

end RichCircles.Cuts.Squares
end
