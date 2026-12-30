module
public import EndTheorem
public import QuantExplicit

@[expose] public section
noncomputable section
namespace RichCircles.Quant

/-- The corollary with an absolute positive saving, for unordered pairs.
The range in the existing rich-circle theorem is existential. -/
theorem unit_distance_power : ∃ c A : ℝ, 0 < c ∧ c < 1/3 ∧ 0 < A ∧
    ∀ P : Finset ℂ, (unitCount P : ℝ) ≤ A * (P.card : ℝ) ^ (4/3 - c) := by
  obtain ⟨c,hc,hc',A,hA,h⟩ := power_of_general RichCircles.richCircleBound
  exact ⟨c,A,hc,hc',hA,h⟩

end RichCircles.Quant
end
