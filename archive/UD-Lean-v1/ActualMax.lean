module
public import ActualJoint

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk Finset Filter GridPatterns
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q]
variable {G : Graph P Q} {π : Partition Q} {p : Params}


namespace Pick
open Edge
def num {T : Type} [Fintype T] (U : T → Prop) := ∑ x, bit (U x)
def vol (E : P → Q → Prop) (U : P → Prop) (V : Q → Prop) :=
  ∑ x, ∑ q, bit (E x q)*bit (U x ∧ V q)
def full {T : Type} : T → Prop := fun _ => True
def total (E : P → Q → Prop) := vol E full full
def excess (E : P → Q → Prop) := total E - (Fintype.card Q : ℝ)
def neg {T : Type} (U : T → Prop) := fun x => ¬ U x
lemma num0 {T : Type} [Fintype T] (U : T → Prop) : 0 ≤ num U :=
  sum_nonneg fun _ _ => bit_nn _
lemma numFull (T : Type) [Fintype T] : num (full (T := T)) = (Fintype.card T : ℝ) := by
  simp [num,full,bit]
lemma numNeg {T : Type} [Fintype T] (U : T → Prop) :
    num (neg U) = (Fintype.card T : ℝ) - num U := by
  simp only [num,neg,Edge.neg,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
lemma totalEq (E : P → Q → Prop) : total E = ∑ x, ∑ q, bit (E x q) := by
  simp [total,vol,full,bit]
lemma totalG (G : Graph P Q) : total G.edge = G.edges := by
  rw [totalEq];rfl
lemma volG [Nonempty P] (G : Graph P Q) (U : P → Prop) (V : Q → Prop) :
    vol G.edge U V / G.edges = boxMass G U V := by
  change _ = ∑ x, G.wp x * ∑ q, G.toQ x q * bit (U x ∧ V q)
  simp only [vol,mul_sum,←mul_assoc,G.backward,sum_div,div_mul_eq_mul_div]
  rfl

structure Maximal (E : P → Q → Prop) (a c γ : ℝ) : Prop where
  ha : 0 < a
  hc : 0 < c
  hg : 0 < γ
  hl : 0 < excess E
  norm : a * (Fintype.card P : ℝ) + c * (Fintype.card Q : ℝ) = 1
  bound : ∀ U V, vol E U V - num V ≤ excess E * (a*num U+c*num V)^(1+γ)

variable {a c γ : ℝ} {E : P → Q → Prop}
namespace Maximal
variable (h : Maximal E a c γ)
include h
lemma range (U : P → Prop) (V : Q → Prop) :
    0 ≤ a*num U+c*num V ∧ a*num U+c*num V ≤ 1 := by
  have k (U : P → Prop) (V : Q → Prop) :=
    add_nonneg (mul_nonneg h.ha.le (num0 U)) (mul_nonneg h.hc.le (num0 V))
  have e := k (neg U) (neg V)
  rw [numNeg,numNeg] at e
  exact ⟨k U V,by linarith only [e,h.norm]⟩

lemma linear (U : P → Prop) (V : Q → Prop) :
    vol E U V - num V ≤ excess E * (a*num U+c*num V) :=
  (h.bound U V).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_self_of_le_one (h.range U V).1 (h.range U V).2 (by linarith [h.hg])) h.hl.le)

lemma delP (x : P) : excess E * a ≤ ((univ.filter fun q => E x q).card : ℝ) := by
  let U := fun y => x = y
  have v : vol E (neg U) full = total E - ((univ.filter fun q => E x q).card : ℝ) := by
    rw [totalEq,eq_sub_iff_add_eq]
    have t : ((univ.filter fun q => E x q).card : ℝ) = ∑ q, bit (E x q) := by simp [bit]
    rw [t,vol,← Edge.split (fun y => ∑ q, bit (E y q)) x,←sum_add_distrib]
    apply sum_congr rfl
    intro y _
    by_cases u : x = y <;> simp [full,neg,U,u,bit]
  have e := h.linear (neg U) full
  have n : num U = 1 := Edge.one x
  rw [v,numFull,numNeg,n,show a*((Fintype.card P:ℝ)-1)+c*Fintype.card Q=1-a by linarith only [h.norm]] at e
  unfold excess at *
  linarith only [e]
lemma delQ (q : Q) : excess E * c ≤ ((univ.filter fun x => E x q).card : ℝ) := by
  let V := fun r => q = r
  have v : vol E full (neg V) = total E - ((univ.filter fun x => E x q).card : ℝ) := by
    rw [totalEq,eq_sub_iff_add_eq]
    have t : ((univ.filter fun x => E x q).card : ℝ) = ∑ x, bit (E x q) := by simp [bit]
    rw [t,vol,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [← Edge.split (fun r => bit (E x r)) q,←sum_add_distrib]
    apply sum_congr rfl
    intro r _
    by_cases u : q = r <;> simp [full,neg,V,u,bit]
  have e := h.linear full (neg V)
  have n : num V = 1 := Edge.one q
  rw [v,numFull,numNeg,n,show a*Fintype.card P+c*((Fintype.card Q:ℝ)-1)=1-c by linarith only [h.norm]] at e
  unfold excess at *
  linarith only [e]
end Maximal
end Pick

end RichCircles.Cuts.Arithmetic
end
