module

public import RichCircles.Detection
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! A simple factor in each nonempty product of distinct discriminants.
All assertions are inside the polynomial ring. The predicate NonSquare
allows a denominator, so it gives nonsquareness in its fraction field. -/
@[expose] public section
namespace RichCircles
noncomputable section
open MvPolynomial Finset
open scoped ComplexConjugate

def NonSquare {R : Type*} [CommRing R] (a : R) : Prop :=
  ∀ x y : R, x ^ 2 = a * y ^ 2 → y = 0

def line (b : ℂ) : Poly := X 0 - C b
def restrictLine (b : ℂ) : Poly →+* Poly :=
  eval₂Hom C (fun j => if j = 0 then C b else X j)

lemma lineDegree (b : ℂ) : (line b).totalDegree = 1 := by
  rw [line, sub_eq_add_neg, totalDegree_add_eq_left_of_totalDegree_lt (by simp),totalDegree_X]

lemma lineNe (b : ℂ) : line b ≠ 0 := by
  intro hz
  have h := lineDegree b
  simp [hz] at h

lemma restrictLineZero (b : ℂ) : restrictLine b (line b) = 0 := by
  simp [restrictLine,line]

lemma lineDvd {b : ℂ} {f : Poly} (hf : restrictLine b f = 0) : line b ∣ f := by
  have aux : ∀ g : Poly, line b ∣ g - restrictLine b g := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a => simp [restrictLine]
    | add p q hp hq =>
      rw [map_add, add_sub_add_comm]
      exact dvd_add hp hq
    | mul_X p j hp =>
      have hx : line b ∣ (X j : Poly) - restrictLine b (X j) := by
        by_cases hj : j = 0
        · simp [hj,restrictLine,line]
        · simp [hj,restrictLine]
      rw [map_mul, show p * X j - restrictLine b p * restrictLine b (X j) =
          (p - restrictLine b p) * X j + restrictLine b p * (X j - restrictLine b (X j)) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hx _)
  simpa only [hf,sub_zero] using aux f

/-- Descent on the degree of a possible denominator. Exactly one copy
of z-b divides the radicand, so this same factor must divide both x and y. -/
lemma simpleFactor {b : ℂ} {g : Poly} (hg : restrictLine b g ≠ 0) :
    NonSquare (line b * g) := by
  intro x y he
  suffices aux : ∀ n : ℕ, ∀ x y : Poly, y.totalDegree = n →
      x^2 = line b * g * y^2 → y = 0 by
    exact aux _ x y rfl he
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v deg eqn
    by_contra hv
    have hu0 : restrictLine b u = 0 := by
      have heq := congrArg (restrictLine b) eqn
      simpa [restrictLineZero] using heq
    obtain ⟨u',rfl⟩ := lineDvd hu0
    have eq1 : line b * u'^2 = g * v^2 := by
      apply mul_left_cancel₀ (lineNe b)
      calc
        _ = (line b * u') ^ 2 := by ring
        _ = _ := by rw [eqn]; ring
    have hv0 : restrictLine b v = 0 := by
      have heq := congrArg (restrictLine b) eq1.symm
      simpa [restrictLineZero,hg] using heq
    obtain ⟨v',rfl⟩ := lineDvd hv0
    have hv' : v' ≠ 0 := fun hz => hv (by rw [hz,mul_zero])
    rw [totalDegree_mul_of_isDomain (lineNe b) hv',lineDegree] at deg
    have eq2 : u'^2 = line b * g * v'^2 := by
      apply mul_left_cancel₀ (lineNe b)
      rw [eq1]
      ring
    exact hv' (ih v'.totalDegree (by omega) u' v' rfl eq2)

def restFactor (b : ℂ) : Poly :=
  (X 1 - C (conj b)) * (line b * (X 1 - C (conj b)) - C 4)

lemma discSplit (b : ℂ) : disc b = line b * restFactor b := by
  unfold disc chordPoly restFactor line
  rw [map_ofNat, map_ofNat]
  ring

lemma restNonzero (b : ℂ) : restrictLine b (restFactor b) ≠ 0 := by
  intro hh
  have he := congrArg (eval ![b,conj b + 1]) hh
  norm_num [restFactor,restrictLine,line] at he

lemma otherNonzero {b c : ℂ} (h : b ≠ c) : restrictLine b (disc c) ≠ 0 := by
  intro hh
  have he := congrArg (eval ![b,conj c + (b - c)⁻¹]) hh
  have hne := sub_ne_zero.mpr h
  norm_num [disc,chordPoly,restrictLine,mul_inv_cancel₀ hne] at he

/-- Every nonempty product of distinct discriminants is nonsquare,
including after allowing polynomial denominators. -/
theorem independentDiscs {b : J → ℂ} (hb : Function.Injective b)
    (s : Finset J) (hs : s.Nonempty) : NonSquare (∏ j ∈ s, disc (b j)) := by
  obtain ⟨j,hj⟩ := hs
  rw [← mul_prod_erase s (fun k => disc (b k)) hj, discSplit (b j), mul_assoc]
  apply simpleFactor
  rw [map_mul,map_prod]
  refine mul_ne_zero (restNonzero _) (prod_ne_zero_iff.mpr ?_)
  intro k hk
  exact otherNonzero (fun he => (mem_erase.mp hk).1 (hb he.symm))

end
end RichCircles
