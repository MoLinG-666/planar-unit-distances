module
public import SquareFailure

/-! Plug the genuine square collision probabilities into the arithmetic
primitives. The score uses the very same square on all three vertices.
Linearity suffices. No independence of the three pair events is used. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Squares
open MeasureTheory Set Real GridPatterns
open scoped Classical

def kernel (h : ℝ) := smoothKernel integrableX h
def charts (h : ℝ) : Charts (kernel h) := smoothCharts integrableX measX h

lemma centered {Z : Frame → ℝ} (hm : Measurable Z) (hi : Integrable Z frames)
    (a s : ℝ) :
    (shifted hm hi).test a s = avgStep Z a s - avgStep Z 0 s := by
  change (∫ ω, delta (a+Z ω) (Z ω) s ∂frames) = _
  have h : Integrable (fun ω => bit (s < Z ω)) frames := by
    simpa only [zero_add] using stepInt hm 0 s
  unfold avgStep delta
  simp only [zero_add,integral_sub (stepInt hm a s) h]

lemma centeredRow (h a s : ℝ) :
    (charts h).row.test a s = R a s - R 0 s := centered measX integrableX a s

lemma centeredCol (h a s : ℝ) :
    (charts h).col.test a s = W 0 s - W a s := by
  change (shifted (Z := fun ω => -X ω) measX.neg integrableX.neg).test a s = _
  rw [centered,W,W]
  ring

variable {V : Type*}

def label (z : V → ℂ) (s : ℝ) (ω : Frame) :=
  square z (scale s ω.1) (offset ω.2)

def pathScore (z : V → ℂ) (x q y : V) (s : ℝ) :=
  ∫ ω, Walk.pathScore (label z s ω x) (label z s ω q) (label z s ω y) ∂frames

lemma scoreEq (z : V → ℂ) (x q y : V) (s : ℝ) :
    pathScore z x q y s = probability z s x y -
      (1/2)*(probability z s x q + probability z s y q) := by
  have h (ω : Frame) : Walk.pathScore (label z s ω x) (label z s ω q) (label z s ω y) =
      bit (hits z s x y ω) - (1/2)*(bit (hits z s x q ω) + bit (hits z s y q ω)) := by
    have eq (a b : Cell) : Walk.eqScore a b = bit (a=b) := rfl
    simp only [Walk.pathScore,eq,hits,label,eq_comm (a := square z _ _ q) (b := square z _ _ y)]
  have i (a b : V) := bitInt frames (hitsMeas z s a b)
  unfold pathScore
  simp_rw [h]
  erw [integral_sub (i x y) (((i x q).add (i y q)).const_mul _),integral_const_mul,
    integral_add (i x q) (i y q),probBit frames (hitsMeas z s x y),
    probBit frames (hitsMeas z s x q),probBit frames (hitsMeas z s y q)]
  rfl

/-- Distances of a path in the two embedded planes. The two edges are
reciprocal. The outer distance in the second plane has logarithm d. -/
structure Distances (z w : V → ℂ) (x q y : V) (j : Jump) : Prop where
  za : ‖z x-z q‖ = exp (-j.a)
  zb : ‖z y-z q‖ = exp (-j.b)
  zu : ‖z x-z y‖ = exp (-j.u)
  wa : ‖w x-w q‖ = exp j.a
  wb : ‖w y-w q‖ = exp j.b
  wd : ‖w x-w y‖ = exp j.d

namespace Distances
variable {z w : V → ℂ} {x q y : V} {j : Jump} (D : Distances z w x q y j)
include D

theorem rowScore (h : ℝ) : pathScore z x q y = (charts h).R j := by
  funext s
  rw [scoreEq,rowEq z D.zu,rowEq z D.za,rowEq z D.zb,Charts.R,Primitive.tri,
    centeredRow,centeredRow,centeredRow]
  ring

theorem colScore (h : ℝ) : (fun s => pathScore w x q y (-s)) = (charts h).W j := by
  funext s
  rw [scoreEq,colEq w D.wd,colEq w D.wa,colEq w D.wb,Charts.W,Primitive.tri,
    centeredCol,centeredCol,centeredCol]
  ring

theorem fullLine :
    (∫ s, pathScore z x q y s) = j.base ∧
    (∫ s, pathScore w x q y (-s)) = j.base := by
  rw [D.rowScore 0,D.colScore 0]
  unfold Charts.R Charts.W Jump.base
  rw [Primitive.triFull,integral_neg,Primitive.triFull]
  exact ⟨rfl,by linarith only [j.balance]⟩

omit D in
def switch (z w : V → ℂ) (x q y : V) (t : ℝ) :=
  choose t (pathScore z x q y) (fun s => pathScore w x q y (-s))

theorem switched (h t : ℝ) :
    Integrable (switch z w x q y t) ∧ (∫ s, switch z w x q y t s) = j.score (kernel h) t := by
  rw [switch,D.rowScore h,D.colScore h]
  exact (charts h).single j t

theorem uniform (t : ℝ) :
    (∫ s, switch z w x q y t s) + j.gain t ≤ j.base + (j.c + 4 * (cutoff + 1/16)) := by
  rw [(D.switched 0 t).2]
  have hh : (kernel 0).cost ≤ cutoff + 1/16 := firstMoment
  exact (j.uniform (kernel 0) t).trans (by linarith only [hh])

theorem endpoint {t h : ℝ} (hh : cutoff ≤ h)
    (he : (t+h ≤ j.a ∧ t+h ≤ j.b) ∨ (j.a+h ≤ t ∧ j.b+h ≤ t)) :
    (∫ s, switch z w x q y t s) ≤ j.base + 2 * tail h := by
  rw [(D.switched h t).2]
  have hm : (kernel h).tail ≤ tail h := spillBound hh
  apply le_trans (b := j.base + 2*(kernel h).tail)
  · rcases he with k|k
    · exact j.left (kernel h) t k.1 k.2
    · exact j.right (kernel h) t k.1 k.2
  linarith only [hm]

end Distances
end RichCircles.Cuts.Squares
end
