module

public import RichCircles.GridStrip

/-! The double agreement is zeroed outside the central interval.
The bound uses the expected tent, never the expectation of a path maximum. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Place
open MeasureTheory
variable {X : Type*} (p : Place X)

theorem doubleBound (f Z : ℝ → ℝ) (hf : Integrable f)
    (hz : Integrable (fun s => f s * Z s))
    (hf0 : ∀ s, 0 ≤ f s) (hhalf : ∀ s, f s ≤ 1/2) (hz1 : ∀ s, Z s ≤ 1)
    (hout : ∀ s, ¬p.center s → Z s = 0)
    {H ρ B : ℝ} (hH : 0 ≤ H) (hρ : 0 ≤ ρ)
    (cover : ∀ s, p.center s → Z s ≤ ρ + p.law.E (fun i => (p.jump i).possible H s))
    (bound : ∀ s, p.center s → p.gain s ≤ B) {ε : ℝ} (he : 0 < ε) :
    ε*(∫ s, f s*Z s) ≤ (ε*ρ + ε^2)*(∫ s, f s) + ε*H + B := by
  let S := ∫ s, f s
  have hs : 0 ≤ S := integral_nonneg hf0
  have hb : 0 ≤ B := (p.gain_nn p.L).trans (bound _ ⟨le_rfl,p.ordered⟩)
  rcases hs.eq_or_lt with h0|hs'
  · have h : (∫ s, f s * Z s) ≤ S :=
      integral_mono hz hf fun s => mul_le_of_le_one_right (hf0 s) (hz1 s)
    change _ ≤ _ * S + _ + _
    rw [← h0,mul_zero,zero_add]
    exact (mul_nonpos_of_nonneg_of_nonpos he.le (h.trans h0.ge)).trans
      (add_nonneg (mul_nonneg he.le hH) hb)
  let r := ε*S
  have hr : 0 ≤ r := mul_nonneg he.le hs
  have hpt (s : ℝ) : r*(f s*Z s) ≤ (r*ρ+B)*f s + (r/2)*p.bands H r s := by
    by_cases h : p.center s
    · exact p.stripPoint hr (hf0 s) (hhalf s) (cover s h) (bound s h)
    · rw [hout s h,mul_zero,mul_zero]
      have hband : 0 ≤ p.bands H r s := p.law.nn (fun i => (p.jump i).strips_nn H r s)
      exact add_nonneg (mul_nonneg (by positivity) (hf0 s)) (mul_nonneg (by positivity) hband)
  have h1 := hf.const_mul (r*ρ+B)
  have h2 := (p.bandInt H r).const_mul (r/2)
  have hi := integral_mono (hz.const_mul r) (h1.add h2) hpt
  simp only [Pi.add_apply,integral_add h1 h2,integral_const_mul] at hi
  have h3 := mul_le_mul_of_nonneg_left (p.bandLen hH hr) (show 0 ≤ r/2 by positivity)
  change r*(∫ s, f s * Z s) ≤ (r*ρ+B)*S + r/2*(∫ s, p.bands H r s) at hi
  change _ ≤ _*S + _ + _
  apply le_of_mul_le_mul_left _ hs'
  unfold r at hi h3
  linarith only [hi,h3]
end RichCircles.Cuts.Place
end
