module
public import QuantActualGridFailure
public import ActualConclusion

/-! Combining the grid and failure estimates with the signed-score terms. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.ActualGrid
open Cuts Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge Walk
open Finset MeasureTheory NumberField Disc
open scoped Classical
set_option maxHeartbeats 800000

variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P] [Field K] [NumberField K]
variable {G : Graph P Q} (l : Layout G K) (π : Partition Q)

def w₂ (G : Graph P Q) (π : Partition Q) (t : Joint (P ⊕ Q)) (x : P) (q : Q) :=
  (G.group π (x,q)).E fun j =>
    bit (t.1 (.inr q) = t.1 (.inr j)) + bit (t.2 (.inr q) = t.2 (.inr j)) - 1

def signed (G : Graph P Q) (π : Partition Q) : Test P Q := fun t _ =>
  G.inc.E fun e => w₁ G t e.1 e.2 + w₂ G π t e.1 e.2

def neg₁ (G : Graph P Q) : Test P Q := fun t _ =>
  G.inc.E fun e => max 0 (-w₁ G t e.1 e.2)

def neg₂ (G : Graph P Q) (π : Partition Q) : Test P Q := fun t _ =>
  G.inc.E fun e => max 0 (-w₂ G π t e.1 e.2)

lemma abs_score :
    total l π (abs₁ G) ≤ total l π (signed G π) + total l π (neg₂ G π) + 2*total l π (neg₁ G) := by
  rw [←total_mul,←total_add,←total_add]
  apply total_mono
  intro t b
  have he : abs₁ G t b = G.inc.E (fun e => |w₁ G t e.1 e.2|) := by rw [G.byCenter]; rfl
  rw [he]
  unfold signed neg₂ neg₁
  rw [←Law.scale,←Law.add,←Law.add]
  apply G.inc.mono
  intro e
  let x := w₁ G t e.1 e.2
  let y := w₂ G π t e.1 e.2
  change |x| ≤ x+y+max 0 (-y)+2*max 0 (-x)
  rw [abs_le]
  constructor <;> linarith only [le_max_left (0:ℝ) (-x),le_max_right (0:ℝ) (-x),
    le_max_right (0:ℝ) (-y)]

lemma S_model (m : Reduction.Model G) : S m.layout π = m.S := by
  apply Mass.cong
  intro v
  have h : (m.layout.sampler π).fraction v = m.f v :=
    funext fun s => m.layout.edgeMinority π v s
  rw [h]

/-- In the original score interface, the remaining estimates concern the
negative scores, recovery and oscillation of clipped orders, and the
joint miss probability. -/
structure Remaining (m : Reduction.Model G) (π : Partition Q) (cR Δ : ℝ) where
  variation : ℝ
  n1 : total m.layout π (neg₁ G) ≤
    Real.sqrt (8*m.S*centralEnergy m.layout π) + 2*0.71 + 2*2.2
  n2 : total m.layout π (neg₂ G π) ≤
    Real.sqrt (8*m.S*centralEnergy m.layout π) + 2*0.71 + 2*2.2
  recovery : variation ≤ Δ + (2.2+2*4.4) + total m.layout π (abs₁ G)
  oscillation : total m.layout π (D G) ≤ 2*variation
  joint : cR ≤ 1.3*tau^gamma*(m.S+tailI m.layout π)+16*tailI m.layout π

def scores {X : Pick.Input} {j : Pick.Choice X selector}
    (h : Candidate X j) {m : Reduction.Model (MaxGraph.G j)} {π : Partition j.t}
    {cR Δ : ℝ} (r : Remaining m π cR Δ) :
    ScoreInputs m.S (SR m.layout π) cR (total m.layout π (D (MaxGraph.G j)))
      (total m.layout π (neg₁ (MaxGraph.G j))) (total m.layout π (neg₂ (MaxGraph.G j) π))
      (centralEnergy m.layout π) Δ (total m.layout π (signed (MaxGraph.G j) π))
      (tailI m.layout π) where
  Z := total m.layout π (Z (MaxGraph.G j))
  iota := total m.layout π (I (MaxGraph.G j))
  abs1 := total m.layout π (abs₁ (MaxGraph.G j))
  variation := r.variation
  n1 := r.n1
  n2 := r.n2
  absScore := abs_score _ _
  integratedRecovery := r.recovery
  oscillation := r.oscillation
  failures := failures _ _
  doubleAgreement := double_agreement _ _
  grid := by
    rw [←S_model π m]
    exact candidate_grid h m.layout π
  joint := r.joint

end RichCircles.Quant.ActualGrid
end
