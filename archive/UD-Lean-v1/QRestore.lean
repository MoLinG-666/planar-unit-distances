module
public import QRestoreBound
public import QNegRecovery

/-! The two score restorations, with degree charges relative to the original graph. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Restore
open Cuts Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge Walk ActualGrid Paths
open Finset MeasureTheory NumberField Disc
open scoped Classical
set_option maxHeartbeats 800000

variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
    (m : Reduction.Model G) (π : Partition Q) (X : P → ℝ) (Y : Q → ℝ) (C : P × Q → ℝ)

lemma cap (big : 50000 < m.S)
    {ρ H : ℝ} (hr : ρ ≤ 1/10^90) (r0 : 0 ≤ ρ) (hh : H ≤ 8*(m.S+τerr m π)) :
    2*G.inc.E (bill m π) + ρ*(T m π + 2*H) ≤ m.S/50000 := by
  have hi : 0 ≤ τerr m π := by
    rw [τerr,←mean_failure]
    exact G.inc.nonneg (mean_failure_nonneg _ _)
  have g := restore_cost big (failures_tail m.layout π) (Moment.actual_kernel 100).2.1.le
    (T_nonneg m π) hi (T_le m π) (ρ:=ρ) (by linarith only [hr])
  exact (add_le_add (bill_mean m π) (mul_le_mul_of_nonneg_left
    (by linarith only [hh] : T m π + 2*H ≤ T m π + 16*(m.S+τerr m π)) r0)).trans g

def restored (a : Data m π X Y C) (big : 50000 < m.S)
    (hq : 1/G.dQ ≤ 1/10^90) (hp : (π.size : ℝ)/G.dP ≤ 1/10^90) :
    Restored m X Y (G.inc.E C) (τerr m π)
      (ActualGrid.total m.layout π (neg₁ G)) (ActualGrid.total m.layout π (neg₂ G π)) where
  W := W₁ m π
  D := D₁ m π Y
  K := K m π Y
  C := C
  nnC := a.nnC
  nnK _ := le_max_left _ _
  overlaps := le_rfl
  budget := (mean₁ m π Y a.nnY).trans
    (cap m π big hq (div_nonneg zero_le_one G.posQ.le)
      ((le_add_of_nonneg_left (G.μ.nonneg a.nnX)).trans a.size))
  neg := negative₁ m π
  restore _ := le_max_right _ _
  linear := linear m π X Y C a
  W₂ := G.inc.E (W₂ m π)
  D₂ := G.inc.E (D₂ m π X)
  neg₂ := negative₂ m π
  restore₂ := (mean₂ m π X a.nnX).trans
    (cap m π big hp (div_nonneg (by positivity) G.posP.le)
      ((le_add_of_nonneg_right (G.κ.nonneg a.nnY)).trans a.size))
  linear₂ := linear₂ m π X Y C a
  heights := heights m π X Y C a

end RichCircles.Quant.Restore
end
