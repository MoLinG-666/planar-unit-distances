module
public import QBudgetMean
public import QRestoreScore
public import QTestsMain

/-! Replacing the averaged central path score by its signed outer score
costs exactly two copies of the integrated incident score. -/

@[expose] public section
noncomputable section
namespace RichCircles.Quant.Budget
open Cuts Walk Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge MeasureTheory Disc
open scoped Classical
set_option maxHeartbeats 1200000
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
  (m : Reduction.Model G) (π : Partition Q) 
open Paths Tail ActualGrid
set_option linter.unusedSectionVars false

lemma signed_outer :
    L₀ m π = 2*(lawT G π).E (fun i => Restore.W m π (src i) (dst i)) := by
  have eq : ActualGrid.signed G π = fun t b =>
      2*(lawT G π).E (fun i => Restore.outer (src i) (dst i) t b) := by
    funext t b
    simp only [ActualGrid.signed,w₁,w₂,lawT,src,dst,Sum.elim_inl,Sum.elim_inr,
      Restore.outer,Law.add]
    rw [←mul_assoc, show (2:ℝ)*(1/2) = 1 by norm_num, one_mul]
    rfl
  rw [L₀,eq,total_mul,total_law m π (lawT G π) (fun i => Restore.outer (src i) (dst i))]
  rfl

lemma signed_eq :
    L₀ m π = 2*main m π + 2*G.inc.E (incident m π) := by
  have e (i : Tag P Q) : Restore.W m π (src i) (dst i) =
      term m π i + 1/2*(incident m π (left i) + incident m π (right i)) := by
    rw [Restore.restore_identity m π (src i) (via i) (dst i)]
    cases i
    · rfl
    · rw [Restore.W_comm m π (src _) (via _),Restore.W_comm m π (dst _) (via _)]
      rfl
  rw [signed_outer]
  simp_rw [e]
  rw [Law.add,mean_term,Law.scale,Law.add,leftE,rightE]
  ring

lemma mean_incident : G.inc.E (incident m π) ≤ 2*β + 5*tau := by
  have h : G.inc.E (incident m π) ≤ G.inc.E (fun e => 2*β + Paths.failure m π e) :=
    Finish.onEdges (fun _ _ hx => incident_le m π hx)
  rw [Law.add,Law.const,mean_failure] at h
  exact h.trans (add_le_add_right (failures_tail m.layout π) _)

def eB := (bdM m π).E (GridPatterns.gap G π)

lemma eB0 : 0 ≤ eB m π :=
  Mass.nn _ fun _ => G.inc.nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

def bB := Vector.cross G π
  (fun p => Tests.reduced (bdM m (Partition.start Q)) (QWin.dom G) (.inl p))
  (fun q => Tests.reduced (bdM m (Partition.start Q)) (QWin.dom G) (.inr q))

lemma boundary :
    2 * (bdM m π).E (Tests.score G π) = eB m π + 2 * bB m π := by
  rw [bB,Tests.reduced_cross,←bd_eq m π,Mass.sub,Mass.mul,eB]
  ring

theorem energy_of_identity (h : High G) {bC : ℝ} (hc : 2*main m π = E₀ m π + 2*bC) :
    E₀ m π + Δ m π + 2*eB m π ≤ 8*G.inc.E (C G (farM m π)) + 50*tau +
      charge m π (T m π) - 2*bC - 4*bB m π := by
  linarith only [aggregate m π h,hc,boundary m π]

theorem signed (h : High G) :
    L₀ m π + Δ m π + 2*eB m π ≤ 4*β + 60*tau + 8*G.inc.E (C G (farM m π)) +
      charge m π (T m π) - 4*bB m π := by
  linarith only [aggregate m π h,signed_eq m π,mean_incident m π,boundary m π]

theorem energy (h : High G) :
    E₀ m π + Δ m π + 2*eB m π ≤ 8*G.inc.E (C G (farM m π)) + 50*tau +
      charge m π (T m π) - 2*Vector.cross G π (Tests.u m) (Tests.f m) - 4*bB m π :=
  energy_of_identity m π h (Tests.identity m π)

end RichCircles.Quant.Budget
end
