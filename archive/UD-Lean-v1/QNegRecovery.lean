module
public import QNegAverage
public import QPathRecovery

@[expose] public section
noncomputable section
namespace RichCircles.Quant.Neg
open Cuts Cuts.Arithmetic Walk ActualGrid Paths
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
    (m : Reduction.Model G) (π : Partition Q)

theorem recovery :
    G.inc.E (deviation m π) ≤ Δ m π + (2.2+2*4.4) + ActualGrid.total m.layout π (abs₁ G) :=
  average m π fun v {_ _ _} hx hy => recover_one m π v hx hy

end RichCircles.Quant.Neg
end
