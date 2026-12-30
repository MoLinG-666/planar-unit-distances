module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! The target of the 16-page draft and its elementary chord equation. -/
@[expose] public section
namespace RichCircles
open scoped Classical
noncomputable section

/-- A centre can be anywhere in the complex plane. -/
def Rich (P : Finset ℂ) (k : ℕ) (q : ℂ) : Prop :=
  k ≤ (P.filter fun p => dist p q = 1).card

/-- The target statement. This definition records the goal without assuming it.
Bounding every finite family Q suffices since an infinite set has finite
subsets of arbitrarily large cardinality. -/
def RichCircleBound : Prop :=
  ∀ b : ℝ, 2 < b → ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ (P Q : Finset ℂ) (k : ℕ), 2 ≤ k → (k : ℝ) ≤ (P.card : ℝ) ^ δ →
      (∀ q ∈ Q, Rich P k q) →
      (Q.card : ℝ) * (k : ℝ) ^ b ≤ C * (P.card : ℝ) ^ 2

/-- A common unit circle gives the chord equation used on page 14. -/
theorem chord {p r q : ℂ} (hp : dist p q = 1) (hr : dist r q = 1) :
    (p - q) / (r - q) + ((p - q) / (r - q))⁻¹ =
      2 - ((dist p r ^ 2 : ℝ) : ℂ) := by
  rw [dist_eq_norm] at hp hr ⊢
  have hp0 : p - q ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; exact one_ne_zero)
  have hr0 : r - q ≠ 0 := norm_ne_zero_iff.mp (by rw [hr]; exact one_ne_zero)
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    show p - r = (p - q) - (r - q) by ring, map_sub,
    ← Complex.inv_eq_conj hp, ← Complex.inv_eq_conj hr, inv_div]
  field_simp
  ring

end
end RichCircles
