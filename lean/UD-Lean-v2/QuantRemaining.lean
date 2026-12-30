module
public import QuantOrders
public import QuantActualGridScores
public import QuantCross

/-! Integrated hypotheses for the explicit rich-circle range. Central
quantities refer to the same incidence graph, layout, and partition. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant
open Cuts Walk Cuts.Arithmetic MeasureTheory
open scoped Classical
set_option maxHeartbeats 800000

namespace ActualGrid
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
    (m : Reduction.Model G) (π : Partition Q)

theorem nonnegative_scale : 0 ≤ m.S := by
  exact Mass.nn _ fun v => integral_nonneg fun s =>
    le_min (G.inc.nonneg fun _ => bit_nn _) (G.inc.nonneg fun _ => bit_nn _)

abbrev τerr := tailI m.layout π
abbrev D₀ := total m.layout π (D G)
abbrev L₀ := total m.layout π (signed G π)
abbrev endMass := SR m.layout π
abbrev E₀ := Disc.centralEnergy m.layout π
abbrev β := (Squares.kernel 100).mean

def charge (T : ℝ) := (1/G.dQ+(π.size : ℝ)/G.dP)*(3*(T+m.S/sigma)+16*(m.S+τerr m π))

/-- Upper bounds to be proved by integrating the two path laws. The
cross terms bC, bB come from three simultaneous tests. -/
structure PathEstimates (bC bB : ℝ) where
  Δ : ℝ
  cF : ℝ
  cR : ℝ
  eB : ℝ
  T : ℝ
  X : P → ℝ
  Y : Q → ℝ
  U : P → Index m.K → ℝ
  V : Q → Index m.K → ℝ
  posΔ : 0 ≤ Δ
  posB : 0 ≤ eB
  posI : 0 ≤ τerr m π
  posT : 0 ≤ T
  sizeT : T ≤ m.S/tau+200
  far : cF ≤ 1.3*sigma^gamma*(m.S+τerr m π)+16*τerr m π
  energy : E₀ m π+Δ+2*eB ≤ 8*cF+50*tau+charge m π T-2*bC-4*bB
  signed : L₀ m π+Δ+2*eB ≤ 4*β+60*tau+8*cF+charge m π T-4*bB
  n1 : total m.layout π (neg₁ G) ≤ Real.sqrt (8*m.S*E₀ m π) + 2*0.71 + 2*2.2
  n2 : total m.layout π (neg₂ G π) ≤ Real.sqrt (8*m.S*E₀ m π) + 2*0.71 + 2*2.2
  recovery : G.inc.E (deviation m π) ≤ Δ + (2.2+2*4.4) + total m.layout π (abs₁ G)
  joint : cR ≤ 1.3*tau^gamma*(m.S+τerr m π)+16*τerr m π
  restored : Restored m X Y cR (τerr m π)
    (total m.layout π (neg₁ G)) (total m.layout π (neg₂ G π))
  predicted : |G.μ.E X+G.κ.E Y-endMass m π| ≤ 2*(cR+τerr m π)
  potential : ∀ x, (weights m.primes).E (fun v => |U x v|) ≤ X x
  edge : G.inc.E (edgeResidual m U V (clipped m π)) ≤ 2*(cR+τerr m π)

variable {m π} {bC bB : ℝ}
def PathEstimates.scores_left (t : PathEstimates m π bC bB) : Remaining m π t.cR t.Δ :=
  ⟨G.inc.E (deviation m π), t.n1,t.n2,t.recovery,clipped_oscillation m π,t.joint⟩

end ActualGrid

/-- A concrete realization of the three integrated vector tests, and
the two-law estimates to be obtained from those labels. -/
structure LabelTests {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P]
    {G : Graph P Q} (m : Reduction.Model G) (k : ℝ) where
  H : Type
  B : Type
  [gH : NormedAddCommGroup H]
  [sH : InnerProductSpace ℝ H]
  [gB : NormedAddCommGroup B]
  [sB : InnerProductSpace ℝ B]
  u : P → H
  v : P → H
  w : P → B
  f : Q → H
  g : Q → B
  sizes : Vector.TestSizes G ((m.S+1)/tau) (m.S+1) u v w
  labels : Vector.CrossTests G (m.S+1) u v f g
  estimates : ∀ π : Partition Q, (π.size : ℝ) ≤ k^(5*tStar^3+1) →
    (π.size : ℝ) / G.dP ≤ 1/10^90 →
    Vector.TestErrors G π ((m.S+1)/tau) (m.S+1) u v w →
    Nonempty (ActualGrid.PathEstimates m π (Vector.cross G π u f) (Vector.cross G π w g))

attribute [instance] LabelTests.gH LabelTests.sH LabelTests.gB LabelTests.sB

end RichCircles.Quant
end
