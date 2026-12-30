module

public import RichCircles.WalkLaw

/-! Entropy estimate with the constants of the four-edge walk lemma. -/
@[expose] public section
noncomputable section
namespace RichCircles.Walk
open Real

/-- Apply the lower tangent bound twice, with intermediate point 1+x/2.
The proof only needs |x| ≤ 1/4. -/
lemma logLower {x : ℝ} (hx : |x| ≤ 1/4) : x - x^2 ≤ log (1+x) := by
  have hh := (abs_le.mp hx).1
  have h1 : 0 < 1+x := by linarith
  have h2 : 0 < 1+x/2 := by linarith
  have h3 : 0 < 2+x := by linarith
  have ha := one_sub_inv_le_log_of_pos h2
  have hb := one_sub_inv_le_log_of_pos (div_pos h1 h2)
  rw [Real.log_div h1.ne' h2.ne'] at hb
  have alg : (1 - (1+x/2)⁻¹) + (1 - ((1+x)/(1+x/2))⁻¹) - (x-x^2) =
      x^2 * (1+4*x+2*x^2) / (4 * (1+x/2) * (1+x)) := by
    field_simp
    ring
  have nn : 0 ≤ 1+4*x+2*x^2 := by nlinarith [sq_nonneg x]
  have np : 0 ≤ x^2 * (1+4*x+2*x^2) / (4 * (1+x/2) * (1+x)) :=
    div_nonneg (mul_nonneg (sq_nonneg _) nn) (by positivity)
  linarith only [alg,np,ha,hb]

def η (δ : ℝ) := δ^4/4

lemma etaSmall {δ x : ℝ} (hd : 0 < δ) (hu : δ < 1/2) (hx : |x| ≤ 1) :
    |η δ * x| ≤ η δ ∧ η δ ≤ 1/4 := by
  have hn : 0 ≤ η δ := by unfold η; positivity
  rw [abs_mul,abs_of_nonneg hn]
  exact ⟨mul_le_of_le_one_right hn hx,by
    unfold η
    have h := pow_le_pow_left₀ hd.le (show δ ≤ 1 by linarith) 4
    linarith⟩

lemma factorPos {δ x : ℝ} (hd : 0 < δ) (hu : δ < 1/2) (hx : |x| ≤ 1) :
    0 < 1 + η δ * x := by
  obtain ⟨h1,h2⟩ := etaSmall hd hu hx
  linarith [(abs_le.mp h1).1]

theorem logGain {Z : Type*} (ν : Law Z) {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/2)
    (f : Z → ℝ) (hf : ∀ z, |f z| ≤ 1) (hc : 3 * δ^4 / 4 ≤ ν.E f) :
    δ^8 / 8 ≤ ν.E (fun z => log (1 + η δ * f z)) := by
  have lb : ν.E (fun z => η δ * f z - (η δ)^2) ≤ ν.E (fun z => log (1+η δ * f z)) := by
    apply ν.mono
    intro z
    obtain ⟨ha,hb⟩ := etaSmall hd hu (hf z)
    have hs := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at hs
    exact (sub_le_sub_left hs _).trans (logLower (ha.trans hb))
  rw [ν.sub,ν.scale,ν.const] at lb
  have hn : 0 ≤ η δ := by unfold η; positivity
  exact le_trans (by
    have h := mul_le_mul_of_nonneg_left hc hn
    unfold η at *
    linarith only [h]) lb

end RichCircles.Walk
end
