module
public import EndIndependentRoots

@[expose] public section
namespace RichCircles.Split
noncomputable section
open MvPolynomial

variable {I K : Type*} [Field K] {p : I → XY}

variable [NumberField K] {u : I → J → K} {H : ℝ}

/-- The six-anchor proposition. The entries are in an arbitrary common number
field with its specified complex embedding. The points and anchors are complex.
The conclusion gives a witness to the bound on the minimum height. -/
theorem sixAnchors {φ : K →+* ℂ} {b : J → XY}
    (distinct : Sep b) (det : Detects p 256)
    (ch : ∀ i j, φ (u i j) + (φ (u i j))⁻¹ = 2 - side (p i) (b j))
    (hu : ∀ i j, u i j ≠ 0)
    (rectangles : ∀ i r, i ≠ r → ∀ j k, j ≠ k →
      h ((u i j * u r k) / (u i k * u r j)) ≤ H) :
    ∃ i j, h (u i j) ≤ sixAnchorConstant * (1 + H) := by
  have : Nonempty I := by
    by_contra h
    exact one_ne_zero (det 1 (by simp) (fun i => (h ⟨i⟩).elim))
  obtain ⟨r⟩ := this
  have ex : ∃ i, (p i).1 ≠ (p r).1 := by
    by_contra! h
    apply lineNe (p r).1
    exact det _ (by rw [lineDegree]; decide) (fun i => by simp [atPoint,line,h i])
  obtain ⟨i,hir⟩ := ex
  have ne : i ≠ r := fun h => hir (congrArg (fun x => (p x).1) h)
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
theorem noLargeRotations {φ : K →+* ℂ} {b : J → XY} {S ε : ℝ}
    (distinct : Sep b) (det : Detects p 256) (ch : ChordData φ u p b)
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
end RichCircles.Split
