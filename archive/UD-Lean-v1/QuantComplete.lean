module
public import QIntegrated
public import QuantBridge

/-! The explicit rich-circle bound and its unit-distance consequence. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant
open Cuts Walk Cuts.Arithmetic
open scoped Classical

/-- The actual maximizing graph satisfies every integrated hypothesis. -/
theorem integrated_estimates : IntegratedEstimates := by
  intro X j a m
  have h : Tail.High (MaxGraph.G j) :=
    ⟨⟨j.A,j.C,a.degrees.maximal⟩,a.degrees.dQ⟩
  exact ⟨Tail.labels m h X.k⟩

/-- Any finite family of rich centres. -/
theorem finite_quantitative : FiniteBound expo rangeStar coeffStar :=
  finite_quantitative_of_estimates integrated_estimates

/-- All centres of unit circles that contain at least k points. -/
theorem quantitative_all_centres
    (P : Finset ℂ) (k : ℕ) (hk : 2 ≤ k) (hr : (k : ℝ) ≤ (P.card : ℝ)^rangeStar) :
    {q : ℂ | Rich P k q}.Finite ∧
    ({q : ℂ | Rich P k q}.ncard : ℝ) ≤ coeffStar * (P.card : ℝ)^2 / (k : ℝ)^expo :=
  quantitative_all_centres_of_estimates integrated_estimates P k hk hr

/-- The cardinality counts each unordered pair once. -/
theorem unit_distance_explicit :
    ∃ A : ℝ, 0 < A ∧ ∀ P : Finset ℂ, (unitCount P : ℝ) ≤
      A * (P.card : ℝ)^((4:ℝ)/3-1/(1.728*10^149)) :=
  unit_distance_explicit_of_estimates integrated_estimates

end RichCircles.Quant
end
