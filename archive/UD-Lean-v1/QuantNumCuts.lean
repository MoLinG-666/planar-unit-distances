module
public import QuantNumStar

@[expose] public section
noncomputable section
namespace RichCircles.Quant
set_option maxHeartbeats 800000

open Finset Cuts Walk Cuts.Arithmetic Cuts.Arithmetic.Edge
open scoped Classical

namespace Labels

variable {P Q T : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {a c : ℝ} (m : Pick.Maximal G.edge a c gamma)

/- Applying the two rectangle bounds cancels the cardinality terms. -/
include m in
lemma cut (U : P → Prop) (V : Q → Prop) :
    (1-h G)*cutGain (a*Pick.num U+c*Pick.num V) ≤ cross G U V := by
  have x := (rectangle m U V).1
  have y := (rectangle m (Pick.neg U) (Pick.neg V)).1
  have e : a*Pick.num (Pick.neg U)+c*Pick.num (Pick.neg V) =
      1-(a*Pick.num U+c*Pick.num V) := by
    rw [Pick.numNeg,Pick.numNeg]
    linarith only [m.norm]
  rw [e,Pick.invert,Pick.numNeg,sub_div] at y
  rw [crossEq,cutGain]
  unfold h at *
  linarith only [x,y]

include m in
lemma rectangle' (U : P → Prop) (V : Q → Prop) :
    boxMass G U V ≤ (a*Pick.num U+c*Pick.num V)^(1+gamma)+Pick.num V/G.edges := by
  have h₀ : 0 ≤ h G := by have := G.edge_pos; unfold h; positivity
  exact (rectangle m U V).1.trans (add_le_add_left
    (mul_le_of_le_one_left (Real.rpow_nonneg (m.range U V).1 _) (by linarith)) _)

include m in
lemma complementary (hd : 1/G.dQ ≤ 1) (U : P → Prop) (V : Q → Prop) {y : ℝ}
    (hy : y ≤ G.κ.E (fun q => bit (Pick.neg V q))) :
    (1-1/G.dQ)*y ≤ cross G U V + (1-(a*Pick.num U+c*Pick.num V))^(1+gamma) := by
  have eq : a*Pick.num (Pick.neg U)+c*Pick.num (Pick.neg V) =
      1-(a*Pick.num U+c*Pick.num V) := by
    rw [Pick.numNeg,Pick.numNeg]
    linarith only [m.norm]
  have e := rectangle' m (Pick.neg U) (Pick.neg V)
  rw [eq] at e
  have z : G.κ.E (fun q => bit (Pick.neg V q)) ≤
      cross G U V + boxMass G (Pick.neg U) (Pick.neg V) := by
    rw [cross,boxMass,←Law.add,G.byCenter]
    apply G.κ.mono
    intro q
    rw [← (G.points q).const (bit (Pick.neg V q))]
    apply (G.points q).mono
    intro x
    by_cases u : U x <;> by_cases v : V q <;> norm_num [bit,Pick.neg,u,v]
  apply (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hd)).trans
  linarith only [e,z,Pick.costQ G (Pick.neg V)]

include m in
lemma matching {A : Finset ℕ} {U : ℕ → P → Prop} {V : ℕ → Q → Prop}
    (count : ∑ j ∈ A, Pick.num (V j) ≤ (Fintype.card Q:ℝ)) {e : ℝ}
    (hh : 0.5-e ≤ ∑ j ∈ A, boxMass G (U j) (V j)) :
    0.5-e-h G ≤ ∑ j ∈ A, (a*Pick.num (U j)+c*Pick.num (V j))^(1+gamma) := by
  have ht := hh.trans (sum_le_sum fun j _ => rectangle' m (U j) (V j))
  rw [sum_add_distrib,←sum_div] at ht
  unfold h
  linarith only [ht,div_le_div_of_nonneg_right count G.edge_pos.le]

end Labels

end RichCircles.Quant
end
