module

public import RichCircles.IndependentRoots

/-! The six-anchor proposition with only the hypotheses in the draft.
Rows are indexed by an arbitrary type. Degree detection supplies two rows.
Only rectangles with different rows and different columns are required. -/
@[expose] public section
namespace RichCircles
noncomputable section
open MvPolynomial

variable {I K : Type*} [Field K] {p : I → ℂ}

lemma twoRows (det : Detects p 256) : ∃ i r, p i ≠ p r := by
  have hrow : Nonempty I := by
    by_contra hn
    apply one_ne_zero (α := Poly)
    exact det 1 (by simp) (fun i => (hn ⟨i⟩).elim)
  obtain ⟨r⟩ := hrow
  by_contra hn
  apply lineNe (p r)
  apply det
  · rw [lineDegree]; decide
  · intro i
    have hp : p i = p r := by
      by_contra h
      exact hn ⟨i,r,h⟩
    simp [atPoint,line,hp]

variable [NumberField K] {u : I → J → K} {H : ℝ}

/-- The height used here equals the logarithmic height in K divided by
the field degree. This is the normalization of the draft. -/
theorem heightNormalization (a : K) :
    h a = Height.logHeight₁ a / (Module.finrank ℚ K : ℝ) := by
  rw [h,NumberField.totalWeight_eq_finrank]

lemma rectHeight (hu : ∀ i j, u i j ≠ 0) (hn : 0 ≤ H)
    (ht : ∀ i r, i ≠ r → ∀ j k, j ≠ k →
      h ((u i j * u r k) / (u i k * u r j)) ≤ H)
    (r i : I) (j k : J) : h (rect (u i) (u r) j k) ≤ H := by
  have h1 : h (1 : K) = 0 := by simp [h]
  by_cases e : i = r
  · rw [e,rect,div_self (div_ne_zero (hu r j) (hu r k)),h1]
    exact hn
  by_cases a : j = k
  · rw [a,rect,div_self (hu i k),div_self (hu r k),div_one,h1]
    exact hn
  have id : rect (u i) (u r) j k = (u i j * u r k) / (u i k * u r j) := by
    simp only [rect,div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  rw [id]
  exact ht i r e j k a

/-- One explicit absolute constant. It is deliberately coarse. -/
def sixAnchorConstant : ℝ := 6 * (coeffConstant + 1)

lemma sixAnchorConstant_pos : 0 < sixAnchorConstant := by
  unfold sixAnchorConstant coeffConstant
  positivity

/-- The six-anchor proposition. The entries are in an arbitrary common number
field with its specified complex embedding. The points and anchors are complex.
The conclusion gives a witness to the bound on the minimum height. -/
theorem sixAnchors {φ : K →+* ℂ} {b : J → ℂ}
    (distinct : Function.Injective b) (det : Detects p 256)
    (ch : ∀ i j, φ (u i j) + (φ (u i j))⁻¹ = 2 - ((dist (p i) (b j) ^ 2 : ℝ) : ℂ))
    (hu : ∀ i j, u i j ≠ 0)
    (rectangles : ∀ i r, i ≠ r → ∀ j k, j ≠ k →
      h ((u i j * u r k) / (u i k * u r j)) ≤ H) :
    ∃ i j, h (u i j) ≤ sixAnchorConstant * (1 + H) := by
  obtain ⟨i,r,hir⟩ := twoRows det
  have ne : i ≠ r := fun h => hir (congrArg p h)
  have hn : 0 ≤ H := by
    refine le_trans ?_ (rectangles i r ne 0 1 (by decide))
    exact div_nonneg (Height.zero_le_logHeight₁ _) (weightPositive K).le
  obtain ⟨i',j,hh⟩ := sixAnchorsOfRootChoice (independentRoots I K)
    r distinct det (show ChordData φ u p b from ch) hu hn (rectHeight hu hn rectangles r)
  refine ⟨i',j,hh.trans ?_⟩
  unfold sixAnchorConstant
  linarith only [Real.log_le_sub_one_of_pos (x := 6) (by norm_num)]

/-- The final numerical contradiction for a table satisfying the selected
height thresholds. The extraction of such a table is a separate part of the paper. -/
theorem noLargeRotations {φ : K →+* ℂ} {b : J → ℂ} {S ε : ℝ}
    (distinct : Function.Injective b) (det : Detects p 256) (ch : ChordData φ u p b)
    (hu : ∀ i j, u i j ≠ 0)
    (small : ∀ i r, i ≠ r → ∀ j k, j ≠ k →
      h ((u i j * u r k) / (u i k * u r j)) ≤ 2 * ε * S)
    (large : ∀ i j, S / 4 ≤ h (u i j))
    (scale : 8 * sixAnchorConstant < S) (accuracy : 16 * sixAnchorConstant * ε ≤ 1) :
    False := by
  obtain ⟨i,j,ub⟩ := sixAnchors distinct det (φ := φ) ch hu small
  have hs : 0 ≤ S := by linarith only [scale,sixAnchorConstant_pos]
  have he := mul_le_mul_of_nonneg_right accuracy hs
  linarith only [ub,large i j,scale,he]

end
end RichCircles
