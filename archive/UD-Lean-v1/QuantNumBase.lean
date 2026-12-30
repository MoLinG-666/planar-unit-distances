module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Exact real estimates in Appendix A

All fractional powers in the estimates of the joint miss probabilities
are real powers. There is no rounding to floating point.
-/

@[expose] public section
noncomputable section
namespace RichCircles.Quant
set_option maxHeartbeats 800000

def tau : ℝ := 1 / 10^15
def sigma : ℝ := 1 / 10^60
def tStar : ℝ := 4 * 10^48
def gamma : ℝ := 33 / 100

lemma tau_pos : 0 < tau := by norm_num [tau]
lemma sigma_pos : 0 < sigma := by norm_num [sigma]
lemma sigma_le_tau : sigma ≤ tau := by norm_num [sigma,tau]
lemma gamma_pos : 0 < gamma := by norm_num [gamma]

/-- Conditional signed shift in the square-grid calculation. -/
def gridMean (r : ℝ) := Real.log 4 - 1 + Real.log (1+r^2)/2 - r/2

lemma gridMean_bounds {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    0 ≤ gridMean r ∧ gridMean r < 0.39 := by
  have hp : 0 < 1+r^2 := by positivity
  unfold gridMean
  rw [Real.log_four_eq]
  constructor
  · by_cases h : r ≤ 0.75
    · linarith [Real.log_nonneg (show 1 ≤ 1+r^2 by nlinarith), Real.log_two_gt_d9]
    · have hj := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
      rw [Real.log_inv] at hj
      have hsmall : (1+r^2)⁻¹ ≤ 0.7 := by
        rw [inv_eq_one_div,div_le_iff₀ hp]
        nlinarith
      linarith [Real.log_two_gt_d9]
  · nlinarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos hp]

lemma sqrt_two_bound : Real.sqrt 2 < 1.415 :=
  (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

lemma grid_absolute {β : ℝ} (hβ : β ≤ 0.39) :
    β + Real.sqrt 2 / 2 < 1.1 ∧ Real.sqrt 2 / 2 < 0.71 := by
  constructor <;> linarith [sqrt_two_bound]

lemma exp_minus_hundred : Real.exp (-100) ≤ 1 / 10^30 := by
  have h : (10:ℝ)^30 ≤ Real.exp 100 := by
    rw [show (100:ℝ) = (100:ℕ) * (1:ℝ) by norm_num, Real.exp_natCast_mul]
    exact le_trans (show (10:ℝ)^30 ≤ 2^100 by norm_num)
      (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _)
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by positivity) h

lemma grid_tail :
    Real.sqrt 2 / 2 * Real.exp (-100) + 2.2 * (2*tau) ≤ 5*tau ∧
    Real.sqrt 2 * Real.exp (-100) + 6 * (4*tau) ≤ 25*tau ∧
    2*Real.log 2 + 4*1.1 < 6 := by
  have h := mul_le_mul sqrt_two_bound.le exp_minus_hundred
    (Real.exp_pos _).le (by norm_num)
  unfold tau
  refine ⟨?_,?_,?_⟩ <;> linarith [Real.log_two_lt_d9]

lemma mask_cost {S : ℝ} (h : 0 ≤ S) :
    8 * (S+2.2) + 4*Real.log 64 < 35 * (S+1) := by
  have hlog : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]
    norm_num
  linarith [Real.log_two_lt_d9]

/-- Check a rational-power inequality by moving the exponent denominator
to the two sides. Used at denominators no larger than 100. -/
lemma ratpow_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {p q : ℕ}
    (hq : 0 < q) (h : a^p ≤ b^q) : a^((p:ℝ)/q) ≤ b := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  apply (Real.rpow_le_rpow_iff (by positivity) hb hq').mp
  rw [← Real.rpow_mul ha,div_mul_cancel₀ _ hq'.ne',Real.rpow_natCast,Real.rpow_natCast]
  exact h

lemma le_ratpow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {p q : ℕ}
    (hq : 0 < q) (h : a^q ≤ b^p) : a ≤ b^((p:ℝ)/q) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  apply (Real.rpow_le_rpow_iff ha (by positivity) hq').mp
  rw [←Real.rpow_mul hb,div_mul_cancel₀ _ hq'.ne',Real.rpow_natCast,Real.rpow_natCast]
  exact h

lemma pow_gamma_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a^33 ≤ b^100) : a^gamma ≤ b := by
  simpa only [gamma,Nat.cast_ofNat] using ratpow_le ha hb (by norm_num : 0 < (100:ℕ)) h

lemma tau_power : tau^gamma ≤ 1.13 / 10^5 :=
  pow_gamma_le tau_pos.le (by norm_num) (by norm_num [tau])

lemma sigma_power : sigma^gamma ≤ 1.6 / 10^20 :=
  pow_gamma_le sigma_pos.le (by norm_num) (by norm_num [sigma])

lemma gamma_bounds {θ : ℝ} (hl : sigma ≤ θ) (hu : θ ≤ tau) :
    1 / 10^20 ≤ θ^gamma ∧ θ^gamma ≤ 1.13 / 10^5 := by
  have hp := sigma_pos.trans_le hl
  refine ⟨le_trans ?_ (Real.rpow_le_rpow sigma_pos.le hl gamma_pos.le),
    (Real.rpow_le_rpow hp.le hu gamma_pos.le).trans tau_power⟩
  simpa only [gamma,Nat.cast_ofNat] using
    (le_ratpow (show (0:ℝ) ≤ 1 / 10^20 by norm_num) sigma_pos.le
      (p := 33) (q := 100) (by norm_num) (by norm_num [sigma]))

/-- Pointwise absorption in (34). No independence is assumed. -/
lemma joint_miss {ℓ f ι j θ η : ℝ}
    (hθ : sigma ≤ θ) (hθ' : θ ≤ tau) (hf : 0 ≤ f) (hf' : f ≤ θ)
    (hi : 0 ≤ ι) (hη : η ≤ 1 / 10^90)
    (hl : 0 ≤ ℓ) (hL : ℓ ≤ 8*(f+ι)) (hjl : j ≤ ℓ)
    (hj : j ≤ 1.01*ℓ^(1+gamma)+η*ℓ) (hfix : ℓ ≤ f+ι+2*j) :
    j ≤ 1.3*θ^gamma*(f+ι) + 16*ι := by
  have hp := sigma_pos.trans_le hθ
  obtain ⟨hb,ht⟩ := gamma_bounds hθ hθ'
  have hpos : 0 ≤ f+ι := by positivity
  by_cases h : ι ≤ f
  · have h16 : ℓ^gamma ≤ 3 * (1.13/10^5) := by
      have h0 := Real.rpow_le_rpow hl (show ℓ ≤ 16*θ by linarith) gamma_pos.le
      rw [Real.mul_rpow (by norm_num) hp.le] at h0
      exact h0.trans (mul_le_mul (pow_gamma_le (by norm_num) (by norm_num) (by norm_num))
        ht (by positivity) (by norm_num))
    rw [Real.rpow_add' hl (show 1 + gamma ≠ 0 by linarith [gamma_pos]),Real.rpow_one] at hj
    have h1 : ℓ ≤ 1.001*(f+ι) := by
      linarith only [hfix,hj,mul_le_mul_of_nonneg_left h16 hl,
        mul_le_mul_of_nonneg_right hη hl,hpos]
    have h2 := Real.rpow_le_rpow hl (show ℓ ≤ 2.002*θ by linarith) gamma_pos.le
    rw [Real.mul_rpow (by norm_num) hp.le] at h2
    have h3 : ℓ^gamma ≤ 1.27 * θ^gamma := h2.trans
      (mul_le_mul_of_nonneg_right (pow_gamma_le (by norm_num) (by norm_num) (by norm_num))
        (by positivity))
    have h4 : η ≤ 0.001 * θ^gamma := by linarith
    linarith only [hj,mul_le_mul_of_nonneg_left h3 hl,
      mul_le_mul_of_nonneg_right h4 hl,
      mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ θ^gamma),
      mul_nonneg (by positivity : 0 ≤ θ^gamma) hpos,hi]
  · linarith only [h,hjl,hL,mul_nonneg (by positivity : 0 ≤ θ^gamma) hpos]

lemma cF_bound {S I cF : ℝ} (hS : 0 ≤ S) (hi : 0 ≤ I) (hi' : I ≤ 5*tau)
    (hc : cF ≤ 1.3*sigma^gamma*(S+I)+16*I) :
    cF ≤ (3/10^20)*(S+1) + 9/10^14 := by
  unfold tau at hi'
  linarith only [hc,hi',hS,mul_le_mul_of_nonneg_right sigma_power (add_nonneg hS hi)]

lemma cR_bound {S I cR : ℝ} (hS : 50000 < S) (hi : 0 ≤ I) (hi' : I ≤ 5*tau)
    (hc : cR ≤ 1.3*tau^gamma*(S+I)+16*I) :
    cR < 0.74*(S/50000) := by
  unfold tau at hi'
  linarith only [hc,hi',hS,mul_le_mul_of_nonneg_right tau_power
    (show 0 ≤ S+I by linarith)]

end RichCircles.Quant
end
