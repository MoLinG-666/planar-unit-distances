module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! The final part of the six-anchor argument, pages 15–16.
All sums include the zero diagonal, so the bound uses six in place of five. -/
@[expose] public section
namespace RichCircles
open Height Finset
noncomputable section

abbrev J := Fin 6
variable {K : Type*} [Field K]

/-- Normalized ratio in one row u with reference row v. -/
def rect (u v : J → K) (j k : J) : K := (u j / u k) / (v j / v k)

/-- Coefficients on the original, unnormalized ratio columns. -/
def coeff (d : J → J → K) (v : J → K) (j k : J) : K := d j k / (v j / v k)

def outSum (d : J → J → K) (u v : J → K) (j : J) :=
  ∑ k, d j k * rect u v j k

def inSum (d : J → J → K) (u v : J → K) (j : J) :=
  ∑ k, d k j * rect u v k j

lemma undo (d : J → J → K) (u v : J → K) (j k : J) :
    d j k * rect u v j k = coeff d v j k * (u j / u k) := by
  simp only [rect, coeff, div_eq_mul_inv]
  ring

/-- Only the equation at j in this row is needed. No division by B until B ≠ 0. -/
theorem recoverSquare (d : J → J → K) (u v : J → K) (j : J)
    (hu : u j ≠ 0)
    (skew : ∀ k, coeff d v k j = -coeff d v j k)
    (ann : ∑ k, coeff d v j k * (u k + (u k)⁻¹) = 0)
    (ha : outSum d u v j ≠ 0) :
    inSum d u v j ≠ 0 ∧ u j ^ 2 = outSum d u v j / inSum d u v j := by
  have a : outSum d u v j = u j * ∑ k, coeff d v j k * (u k)⁻¹ := by
    unfold outSum
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    rw [undo, div_eq_mul_inv]
    ring
  have b : inSum d u v j * u j = -(∑ k, coeff d v j k * u k) := by
    unfold inSum
    rw [sum_mul, ← sum_neg_distrib]
    apply sum_congr rfl
    intro k _
    rw [undo, skew k, mul_assoc, div_mul_cancel₀ _ hu, neg_mul]
  simp only [mul_add, sum_add_distrib] at ann
  have ident : u j ^ 2 * inSum d u v j = outSum d u v j := by
    calc
      _ = u j * (inSum d u v j * u j) := by ring
      _ = outSum d u v j := by rw [b, a, ← eq_neg_of_add_eq_zero_right ann]
  have hb : inSum d u v j ≠ 0 := by
    intro h
    exact ha (by rw [← ident, h, mul_zero])
  exact ⟨hb, (eq_div_iff hb).mpr ident⟩

variable [NumberField K]

/-- The draft's height, with the sum over places divided by the field degree.
NumberField.totalWeight_eq_finrank identifies the denominator with [K : ℚ]. -/
def h (x : K) : ℝ := logHeight₁ x / (totalWeight K : ℝ)

lemma weightPositive (K : Type*) [Field K] [NumberField K] :
    0 < (totalWeight K : ℝ) := by exact_mod_cast NumberField.totalWeight_pos K

lemma sumProducts (a b : J → K) (D H : ℝ)
    (ha : ∀ k, h (a k) ≤ D) (hb : ∀ k, h (b k) ≤ H) :
    h (∑ k, a k * b k) ≤ Real.log 6 + 6 * (D + H) := by
  have hw := weightPositive K
  unfold h at *
  apply (div_le_iff₀ hw).mpr
  have hterms : ∑ k, logHeight₁ (a k * b k) ≤
      ∑ _k : J, (D + H) * (totalWeight K : ℝ) := by
    apply sum_le_sum
    intro k _
    refine (logHeight₁_mul_le _ _).trans ?_
    rw [add_mul]
    exact add_le_add ((div_le_iff₀ hw).mp (ha k)) ((div_le_iff₀ hw).mp (hb k))
  refine (logHeight₁_sum_le univ (fun k => a k * b k)).trans ?_
  refine (add_le_add le_rfl hterms).trans ?_
  simp only [sum_const, card_univ, J, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  exact le_of_eq (by ring)

lemma heightFromSquare {x A B : K} (he : x ^ 2 = A / B) :
    2 * h x ≤ h A + h B := by
  have hab : logHeight₁ (x ^ 2) ≤ logHeight₁ A + logHeight₁ B := by
    rw [he, div_eq_mul_inv]
    simpa only [logHeight₁_inv] using logHeight₁_mul_le A B⁻¹
  rw [logHeight₁_pow, Nat.cast_ofNat] at hab
  unfold h
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right hab (weightPositive K).le

/-- The final height estimate once the coefficient and row hypotheses hold. -/
theorem entryBound (d : J → J → K) (u v : J → K) (j : J) (D H : ℝ)
    (hu : u j ≠ 0)
    (skew : ∀ k, coeff d v k j = -coeff d v j k)
    (ann : ∑ k, coeff d v j k * (u k + (u k)⁻¹) = 0)
    (ha : outSum d u v j ≠ 0)
    (hd : ∀ a b, h (d a b) ≤ D) (ht : ∀ a b, h (rect u v a b) ≤ H) :
    h (u j) ≤ Real.log 6 + 6 * (D + H) := by
  have hs := (recoverSquare d u v j hu skew ann ha).2
  have hA : h (outSum d u v j) ≤ Real.log 6 + 6 * (D + H) :=
    sumProducts (d j) (rect u v j) D H (hd j) (ht j)
  have hB : h (inSum d u v j) ≤ Real.log 6 + 6 * (D + H) :=
    sumProducts (fun k => d k j) (fun k => rect u v k j) D H
      (fun k => hd k j) (fun k => ht k j)
  linarith only [heightFromSquare hs, hA, hB]

end
end RichCircles
