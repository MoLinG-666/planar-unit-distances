module

public import RichCircles.Flips

/-! Handle exceptional rows by polynomial detection. A double root at a
measured row does not justify cancellation at that row. -/
@[expose] public section
namespace RichCircles
noncomputable section
open MvPolynomial Finset
open scoped ComplexConjugate

abbrev Poly := MvPolynomial (Fin 2) ℂ
def atPoint (p : ℂ) : Poly →+* ℂ := eval ![p,conj p]

/-- Degree detection at the actual points, in the z,w coordinates. -/
def Detects {I : Type*} (p : I → ℂ) (D : ℕ) : Prop :=
  ∀ f : Poly, f.totalDegree ≤ D → (∀ i, atPoint (p i) f = 0) → f = 0

def chordPoly (b : ℂ) : Poly := C 2 - (X 0 - C b) * (X 1 - C (conj b))
def disc (b : ℂ) : Poly := (chordPoly b) ^ 2 - C 4

lemma degreeChord (b : ℂ) : (chordPoly b).totalDegree ≤ 2 := by
  unfold chordPoly
  refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_mul _ _).trans ?_
  have aux (j : Fin 2) (a : ℂ) : (X j - C a : Poly).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by simp)
  exact Nat.add_le_add (aux _ _) (aux _ _)

lemma degreeDisc (b : ℂ) : (disc b).totalDegree ≤ 4 := by
  unfold disc
  refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
  exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (degreeChord b))

lemma discNonzero (b : ℂ) : disc b ≠ 0 := by
  intro he
  have hh := congrArg (eval ![b + 1, conj b + 1]) he
  norm_num [disc,chordPoly] at hh

lemma evalChord (p b : ℂ) :
    atPoint p (chordPoly b) = 2 - ((dist p b ^ 2 : ℝ) : ℂ) := by
  rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub]
  simp [atPoint,chordPoly]

variable {K I : Type*} [Field K] {φ : K →+* ℂ} {u : I → J → K}
  {p : I → ℂ} {b : J → ℂ}

lemma evalDiscZero (ch : ChordData φ u p b) (hu : ∀ i j, u i j ≠ 0) (i : I) (j : J)
    (he : u i j = (u i j)⁻¹) : atPoint (p i) (disc (b j)) = 0 := by
  have hp : φ (u i j) * φ (u i j) = 1 := by
    rw [← map_mul, show u i j * u i j = 1 from
      calc u i j * u i j = u i j * (u i j)⁻¹ := congrArg (u i j * ·) he
           _ = 1 := mul_inv_cancel₀ (hu i j), map_one]
  have he' : (φ (u i j))⁻¹ = φ (u i j) := by
    rw [← map_inv₀, ← he]
  unfold disc
  rw [map_sub,map_pow,evalChord,← ch i j,he']
  have h4 : atPoint (p i) (C 4) = 4 := by simp [atPoint]
  rw [h4]
  calc
    _ = 4 * (φ (u i j) * φ (u i j)) - 4 := by ring
    _ = 0 := by rw [hp]; ring

/-- For every pair of columns a single measured row avoids both double roots. -/
theorem pairAway (ch : ChordData φ u p b) (hu : ∀ i j, u i j ≠ 0)
    (det : Detects p 256) (j k : J) : ∃ i, u i j ≠ (u i j)⁻¹ ∧ u i k ≠ (u i k)⁻¹ := by
  by_contra hn
  apply mul_ne_zero (discNonzero (b j)) (discNonzero (b k))
  apply det
  · exact (totalDegree_mul _ _).trans ((Nat.add_le_add (degreeDisc _) (degreeDisc _)).trans
      (show 4 + 4 ≤ 256 by decide))
  · intro i
    rw [map_mul]
    by_cases hj : u i j = (u i j)⁻¹
    · rw [evalDiscZero ch hu i j hj, zero_mul]
    · have hk : u i k = (u i k)⁻¹ := by
        by_contra he
        exact hn ⟨i,hj,he⟩
      rw [evalDiscZero ch hu i k hk, mul_zero]

/-- A low-degree polynomial that vanishes away from the jth double roots
vanishes identically. Multiplication by the discriminant costs four degrees. -/
theorem removeExceptional (ch : ChordData φ u p b) (hu : ∀ i j, u i j ≠ 0)
    (det : Detects p 256) (j : J) (g : Poly) (dg : g.totalDegree ≤ 2)
    (van : ∀ i, u i j ≠ (u i j)⁻¹ → atPoint (p i) g = 0) : g = 0 := by
  have hprod : disc (b j) * g = 0 := by
    apply det
    · exact (totalDegree_mul _ _).trans ((Nat.add_le_add (degreeDisc _) dg).trans
        (show 4 + 2 ≤ 256 by decide))
    · intro i
      rw [map_mul]
      by_cases hj : u i j = (u i j)⁻¹
      · rw [evalDiscZero ch hu i j hj, zero_mul]
      · rw [van i hj, mul_zero]
  exact (mul_eq_zero.mp hprod).resolve_left (discNonzero _)

theorem lawFromStable (ch : ChordData φ u p b) (hu : ∀ i j, u i j ≠ 0)
    (det : Detects p 256) (stable : Stable u) : RelationLaw u := by
  intro c hd rel
  have sk := skewFromFlips stable (pairAway ch hu det) c hd rel
  refine ⟨sk, ?_⟩
  intro i j
  let g : Poly := ∑ k, C (φ (c j k)) * chordPoly (b k)
  have dg : g.totalDegree ≤ 2 := by
    apply totalDegree_finsetSum_le
    intro k _
    exact (totalDegree_mul _ _).trans (by simpa using degreeChord (b k))
  have eg (r : I) : atPoint (p r) g = φ (∑ k, c j k * (u r k + (u r k)⁻¹)) := by
    have ec (a z : ℂ) : atPoint a (C z) = z := by simp [atPoint]
    unfold g
    simp only [map_sum,map_mul,map_add,map_inv₀,evalChord,ec,ch r]
  have hg : g = 0 := by
    apply removeExceptional ch hu det j g dg
    intro r hr
    rw [eg,annihilateAway stable c hd rel sk r j hr,map_zero]
  apply φ.injective
  rw [← eg i,hg,map_zero,map_zero]

/-- The root-choice assertion proved in IndependentRoots.lean.
No heights, minimality, or bounds on the number of rows appear in this goal. -/
def RootChoiceClaim (I K : Type*) [Field K] : Prop :=
  ∀ (φ : K →+* ℂ) (u : I → J → K) (p : I → ℂ) (b : J → ℂ),
    Function.Injective b → Detects p 256 → ChordData φ u p b →
    (∀ i j, u i j ≠ 0) → Stable u

theorem sixAnchorsOfRootChoice [NumberField K] (roots : RootChoiceClaim I K)
    (ref : I) (distinct : Function.Injective b) (det : Detects p 256)
    (ch : ChordData φ u p b) (hu : ∀ i j, u i j ≠ 0)
    {H : ℝ} (hn : 0 ≤ H) (ht : ∀ i a b, h (rect (u i) (u ref) a b) ≤ H) :
    ∃ i j, h (u i j) ≤ Real.log 6 + 6 * (coeffConstant * (1 + H) + H) :=
  sixAnchorsOfRelationLaw ref ch hu hn ht
    (lawFromStable ch hu det (roots φ u p b distinct det ch hu))

end
end RichCircles
