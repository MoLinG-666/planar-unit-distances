module
public import QuantRemaining
public import QuantUnit
public import EndAll

/-! The exact interface between the integrated estimates and the numerical
conclusion. QuantComplete supplies these inputs from the actual graph. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant
open Cuts Walk Cuts.Arithmetic MeasureTheory
open scoped Classical

set_option maxHeartbeats 1400000

/-- The remaining construction is explicit in the statement. No numerical
incidence theorem or geometric discrepancy gap is assumed. -/
def IntegratedEstimates : Prop :=
  ∀ (X : Pick.Input) (j : Pick.Choice X selector), Candidate X j →
    ∀ m : Reduction.Model (MaxGraph.G j), Nonempty (LabelTests m X.k)

theorem candidate_contradiction {X : Pick.Input} {j : Pick.Choice X selector}
    (a : Candidate X j) {m : Reduction.Model (MaxGraph.G j)} (v : LabelTests m X.k) :
    False := by
  let G := MaxGraph.G j
  have n : (Fintype.card j.s:ℝ) ≤ X.N := by
    rw [Fintype.card_coe]
    exact Nat.cast_le.mpr (Finset.card_le_univ _)
  have hs := ActualGrid.nonnegative_scale m
  obtain ⟨π,sz,rep,err⟩ := Vector.three_tests G a.rich a.range
    a.degrees.dP a.degrees.dQ n v.sizes
  obtain ⟨t⟩ := v.estimates π sz rep err
  have gap := Disc.central_energy m.layout π
  have he := le_trans (by norm_num : (0:ℝ) ≤ 7.5/10^10) gap.le
  have budget := Vector.path_budget_of_tests G π err v.labels hs he t.posΔ
    t.posI t.posB t.posT t.sizeT (Moment.actual_kernel 100).2.1.le
    (ActualGrid.failures_tail m.layout π) t.far a.degrees.dQ rep t.energy t.signed
  have c := numerical_conclusion budget gap (ActualGrid.scores a t.scores_left)
  have cmp := t.restored.compare c t.predicted
  apply a.no_usable m t.U c.growth
  exact usable_probability a.binary c cmp budget.tail _ _
    (cost_pos m t.U) (mean_prediction m t.U t.V (ActualGrid.clipped m π) t.edge
      (ActualGrid.clipped_identity m π).le)
    (upper_height m t.potential) (t.restored.lower c)

theorem finite_quantitative_of_estimates (H : IntegratedEstimates) :
    FiniteBound expo rangeStar coeffStar := by
  apply finite_of_no_candidate
  intro X j a
  obtain ⟨m⟩ := a.degrees.model
  obtain ⟨v⟩ := H X j a m
  exact candidate_contradiction a v

theorem quantitative_all_centres_of_estimates (H : IntegratedEstimates)
    (P : Finset ℂ) (k : ℕ) (hk : 2 ≤ k) (hr : (k : ℝ) ≤ (P.card : ℝ)^rangeStar) :
    {q : ℂ | Rich P k q}.Finite ∧
    ({q : ℂ | Rich P k q}.ncard : ℝ) ≤ coeffStar * (P.card : ℝ)^2 / (k : ℝ)^expo := by
  let S := {q : ℂ | Rich P k q}
  have k0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have bound (Q : Finset ℂ) (h : (Q : Set ℂ) ⊆ S) :
      (Q.card : ℝ) ≤ coeffStar * (P.card : ℝ)^2 / (k : ℝ)^expo :=
    (le_div_iff₀ (Real.rpow_pos_of_pos k0 _)).mpr
      (finite_quantitative_of_estimates H P Q k hk hr (fun _ hq => h hq))
  have fin : S.Finite := by
    by_contra hi
    obtain ⟨n,hn⟩ := exists_nat_gt (coeffStar * (P.card : ℝ)^2 / (k : ℝ)^expo)
    obtain ⟨Q,hQ,rfl⟩ := Set.Infinite.exists_subset_card_eq hi n
    exact hn.not_ge (bound Q hQ)
  refine ⟨fin,?_⟩
  rw [Set.ncard_eq_toFinset_card S fin]
  exact bound fin.toFinset (fun _ h => fin.mem_toFinset.mp h)

theorem unit_distance_explicit_of_estimates (H : IntegratedEstimates) :
    ∃ A : ℝ, 0 < A ∧ ∀ P : Finset ℂ, (unitCount P : ℝ) ≤
      A * (P.card : ℝ)^((4:ℝ)/3-1/(2.7*10^138)) :=
  unit_of_appendix (finite_quantitative_of_estimates H)

end RichCircles.Quant
end
