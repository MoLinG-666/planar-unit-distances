import QuantComplete

/- Read this file first. The two targets spell out the counts, range,
and exponents without any project-specific hypotheses. -/
open RichCircles RichCircles.Quant
open scoped Classical

/-- All centres, including those outside P. -/
theorem rich_unit_circles (P : Finset ℂ) (k : ℕ) (hk : 2 ≤ k)
    (hr : (k : ℝ) ≤ (P.card : ℝ)^((1:ℝ)/(6*(4*10^48)^3))) :
    {q : ℂ | k ≤ (P.filter (fun p => dist p q = 1)).card}.Finite ∧
    ({q : ℂ | k ≤ (P.filter (fun p => dist p q = 1)).card}.ncard : ℝ) ≤
      4*(4*10^48)^210*(P.card : ℝ)^2 / (k : ℝ)^((151:ℝ)/50) :=
  quantitative_all_centres P k hk hr

/-- Unordered pairs. The unit distance condition excludes the diagonal. -/
theorem unit_distances :
    ∃ A : ℝ, 0 < A ∧ ∀ P : Finset ℂ,
      ((P.sym2.filter (Sym2.lift ⟨fun x y => dist x y = 1,
        by intro x y; dsimp; rw [dist_comm]⟩)).card : ℝ) ≤
        A * (P.card : ℝ)^((4:ℝ)/3 - 1/(1.728*10^149)) :=
  unit_distance_explicit

/-- Exact value of the numerical improvement. -/
theorem improved_exponent :
    saving expo rangeStar = rangeStar/450 ∧
    rangeStar/450 = 1/(1.728*10^149) ∧
    rangeStar/450 = (4/3)*(rangeStar/600) ∧
    rangeStar/600 < rangeStar/450 := by
  norm_num [saving,expo,rangeStar,tStar]

#check rich_unit_circles
#check unit_distances
#check paper_threshold
#check explicit_choice
#check improved_exponent
#check unit_of_appendix
#print IntegratedEstimates
#check integrated_estimates
#check quantitative_all_centres
#check unit_distance_explicit

#print axioms rich_unit_circles
#print axioms unit_distances
#print axioms unit_distance_power
#print axioms improved_exponent
#print axioms paper_threshold
#print axioms explicit_choice
#print axioms transfer
#print axioms double_count
#print axioms rich_sum
#print axioms plane_count
#print axioms small_rich
#print axioms get_candidate
#print axioms Candidate.agreement
#print axioms Moment.signed
#print axioms Moment.absolute
#print axioms Moment.clipped_path
#print axioms Vector.three_tests
#print axioms Vector.path_budget_of_tests
#print axioms Disc.actual_energy
#print axioms Disc.central_energy
#print axioms PathBudget.absorb
#print axioms ActualGrid.double_agreement
#print axioms ActualGrid.candidate_grid
#print axioms ActualGrid.failures_tail
#print axioms ActualGrid.clipped_identity
#print axioms ActualGrid.clipped_oscillation
#print axioms numerical_conclusion
#print axioms usable_probability
#print axioms dimension_bound
#print axioms common_columns
#print axioms sixAnchorsSharp
#print axioms sixAnchorsContradiction
#print axioms QWin.independent
#print axioms Tests.sizes
#print axioms Tests.labels
#print axioms Tests.identity
#print axioms Tail.pool_split
#print axioms Tail.J_far
#print axioms Tail.J_all
#print axioms Budget.energy
#print axioms Budget.signed
#print axioms Neg.n1
#print axioms Neg.n2
#print axioms Neg.recovery
#print axioms Tail.heights
#print axioms Tail.predicted
#print axioms Tail.potential
#print axioms Tail.edge_bound
#print axioms Restore.restored
#print axioms Tail.path_estimates
#print axioms Tail.labels
#print axioms integrated_estimates
#print axioms candidate_contradiction
#print axioms finite_quantitative
#print axioms quantitative_all_centres
#print axioms unit_of_appendix
#print axioms unit_distance_explicit
