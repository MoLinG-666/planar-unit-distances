import EndAll

/- A separate reader's check. This statement uses just the usual distance
and cardinality. The last line of the proof applies the theorem directly. -/
open scoped Classical

theorem k_rich_unit_circles :
    ∀ b : ℝ, 2 < b → ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ (P : Finset ℂ) (k : ℕ), 2 ≤ k → (k : ℝ) ≤ (P.card : ℝ)^δ →
        {q : ℂ | k ≤ (P.filter fun x => dist x q = 1).card}.Finite ∧
        ({q : ℂ | k ≤ (P.filter fun x => dist x q = 1).card}.ncard : ℝ)
          ≤ C * (P.card : ℝ)^2 / (k : ℝ)^b :=
  RichCircles.allRichCentres

#print k_rich_unit_circles
#print axioms k_rich_unit_circles
