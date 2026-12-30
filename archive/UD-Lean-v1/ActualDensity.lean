module
public import ActualMax

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk Finset Filter GridPatterns
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {π : Partition Q} {p : Params}


namespace Pick
open Edge
lemma mpos (G : Graph P Q) (U : P → Prop) (V : Q → Prop) : 0 ≤ mass G U V :=
  G.inc.nonneg fun _ => add_nonneg (bit_nn _) (bit_nn _)
lemma cpos (G : Graph P Q) (U : P → Prop) (V : Q → Prop) : 0 ≤ cross G U V :=
  G.inc.nonneg fun _ => bit_nn _
lemma invert (G : Graph P Q) (U : P → Prop) (V : Q → Prop) :
    boxMass G (Pick.neg U) (Pick.neg V) = 1 - mass G U V + boxMass G U V := by
  unfold boxMass mass
  rw [← G.inc.const 1,← Law.sub,← Law.add]
  apply Law.congr
  intro e
  by_cases u : U e.1 <;> by_cases v : V e.2 <;> norm_num [Pick.neg,bit,u,v]
lemma costQ (G : Graph P Q) (V : Q → Prop) :
    num V / G.edges ≤ (1/G.dQ)*G.κ.E (fun q => bit (V q)) := by
  change _ ≤ (1/G.dQ) * ∑ q, G.wq q*bit (V q)
  rw [num,sum_div,mul_sum]
  apply sum_le_sum
  intro q _
  by_cases h : V q
  · rw [bit_of h,mul_one,Graph.wq,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by rw [one_div,inv_mul_eq_div];exact (one_le_div G.posQ).mpr (G.dq_low q)) G.edge_pos.le
  · simp [bit_not h]
lemma half (G : Graph P Q) (hd : 1/G.dQ ≤ 1/32) : 1/2 ≤ excess G.edge / G.edges := by
  have h := costQ G full
  rw [numFull,show (fun q : Q => bit (full q)) = fun _ => 1 by ext; simp [bit,full],Law.const] at h
  rw [excess,totalG,sub_div,div_self G.edge_pos.ne']
  linarith only [hd,h]

variable {a c γ : ℝ}
namespace Maximal
variable (h : Maximal G.edge a c γ)
include h
lemma deleted (U : P → Prop) (V : Q → Prop) :
    excess G.edge / G.edges * (a*num U+c*num V) ≤ mass G U V - boxMass G U V := by
  have e := h.linear (Pick.neg U) (Pick.neg V)
  rw [numNeg,numNeg,show a*((Fintype.card P : ℝ)-num U)+c*((Fintype.card Q : ℝ)-num V) =
    1-(a*num U+c*num V) by linarith only [h.norm]] at e
  have k := invert G U V
  rw [← volG] at k
  rw [show mass G U V-boxMass G U V = 1 - vol G.edge (Pick.neg U) (Pick.neg V)/G.edges by linarith only [k],
      div_mul_eq_mul_div,le_sub_comm,div_le_iff₀ G.edge_pos, sub_mul,div_mul_cancel₀ _ G.edge_pos.ne']
  have z := num0 V
  rw [excess,totalG] at *
  linarith only [e,z]

lemma high (U : P → Prop) (V : Q → Prop) {s : ℝ} (hs : a*num U + c*num V ≤ s) :
    boxMass G U V ≤ (mass G U V - boxMass G U V)*s^γ + (1/G.dQ)*mass G U V := by
  have a0 := (h.range U V).1
  have e := div_le_div_of_nonneg_right (h.bound U V) G.edge_pos.le
  rw [sub_div,volG,Real.rpow_add_of_nonneg a0 zero_le_one h.hg.le,Real.rpow_one,←mul_assoc,
    ← div_mul_eq_mul_div,←div_mul_eq_mul_div] at e
  refine (sub_le_iff_le_add.mp e).trans (add_le_add ?_ ?_)
  · exact mul_le_mul (h.deleted U V) (Real.rpow_le_rpow a0 hs h.hg.le)
      (Real.rpow_nonneg a0 _) (sub_nonneg.mpr (rect_le G U V))
  · rw [massEq]
    exact (costQ G V).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (G.μ.nonneg fun _ => bit_nn _)) (one_div_pos.mpr G.posQ).le)

lemma smallBox (hd : 1/G.dQ ≤ 1/32) (U : P → Prop) (V : Q → Prop)
    {s : ℝ} (hs : mass G U V ≤ s) :
    boxMass G U V ≤ ((2*s)^γ+1/G.dQ)*mass G U V := by
  have hh := mul_le_mul_of_nonneg_right (half G hd) (h.range U V).1
  have z : 0 ≤ boxMass G U V := G.inc.nonneg fun _ => bit_nn _
  have l : a*num U + c*num V ≤ 2*s := by linarith only [hh,h.deleted U V,z,hs]
  rw [add_mul,mul_comm ((2*s)^γ)]
  exact (h.high U V l).trans (add_le_add_left
    (mul_le_mul_of_nonneg_right (sub_le_self _ z) (Real.rpow_nonneg ((h.range U V).1.trans l) _)) _)
end Maximal
end Pick

end RichCircles.Cuts.Arithmetic
end
