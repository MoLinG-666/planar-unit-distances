module
public import QNegBlock
/-! The local score and discrepancy identities for the two incidence laws. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Neg
open Cuts Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge Walk ActualGrid
open Finset
open scoped Classical
set_option maxHeartbeats 800000

variable {T L : Type}
def score (r c : T → L) (x y : T) :=
  bit (r x = r y)+bit (c x = c y)-1

lemma pattern (r c : T → L) (R C : L) (A Y F : T → Prop)
    (same : ∀ x y, (A x ↔ A y) ↔ (Y x ↔ Y y))
    (good : ∀ x, ¬F x → ((r x = R ↔ Y x) ∧ (c x = C ↔ ¬Y x))) :
    Pattern A F (score r c) := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    unfold score
    constructor
    · linarith only [bit_nn (r x = r y),bit_nn (c x = c y)]
    · linarith only [bit_le (r x = r y),bit_le (c x = c y)]
  · intro x y ax ay fx fy
    obtain ⟨rx,cx⟩ := good x fx
    obtain ⟨ry,cy⟩ := good y fy
    have rn : r x ≠ r y := fun e => ay ((same x y).mpr
      (rx.symm.trans ((iff_of_eq (congrArg (· = R) e)).trans ry)) |>.mp ax)
    have cn : c x ≠ c y := fun e => ay ((same x y).mpr
      (not_iff_not.mp (cx.symm.trans ((iff_of_eq (congrArg (· = C) e)).trans cy))) |>.mp ax)
    rw [score,bit_not rn,bit_not cn]; norm_num
  · intro x y ax ay fx fy
    obtain ⟨rx,cx⟩ := good x fx
    obtain ⟨ry,cy⟩ := good y fy
    have e := (same x y).mp (iff_of_false ax ay)
    by_cases h : Y x
    · rw [score,bit_of ((rx.mpr h).trans (ry.mpr (e.mp h)).symm)]
      linarith only [bit_nn (c x = c y)]
    · rw [score,bit_of ((cx.mpr h).trans (cy.mpr (mt e.mpr h)).symm)]
      linarith only [bit_nn (r x = r y)]

variable {P Q : Type} [Fintype P] [Fintype Q] (G : Graph P Q) (π : Partition Q)
    (t : Joint (P ⊕ Q))

def discrepancy (a : PartitionBits (P ⊕ Q)) (e : P × Q) (l : P ⊕ Q → Bool) :=
  freq (G.points e.2) (fun x => a (.inl x)) l -
  freq (G.group π e) (fun q => a (.inr q)) l

def distSq (e : P × Q) :=
  (∑ l, (discrepancy G π t.1 e l)^2) + ∑ l, (discrepancy G π t.2 e l)^2

def miss (e : P × Q) := bit (¬hit t.1 e ∧ ¬hit t.2 e)

def loss₁ (e : P × Q) := (G.group π e).E (fun j => miss t (e.1,j))
def loss₂ (e : P × Q) := (G.points e.2).E (fun x => miss t (x,e.2))

lemma two_cells (e : P × Q) (z : P ⊕ Q) :
    (discrepancy G π t.1 e (t.1 z) + discrepancy G π t.2 e (t.2 z))^2 ≤ 2*distSq G π t e := by
  have h (a : PartitionBits (P ⊕ Q)) :
      (discrepancy G π a e (a z))^2 ≤ ∑ l, (discrepancy G π a e l)^2 :=
    single_le_sum (fun _ _ => sq_nonneg _) (mem_univ _)
  unfold distSq
  linarith only [h t.1,h t.2,sq_nonneg (discrepancy G π t.1 e (t.1 z) - discrepancy G π t.2 e (t.2 z))]

lemma oneCell (p : Law T) (r : T → L) (l : L) :
    freq p r l = p.E (fun i => bit (l=r i)) := by
  apply p.congr
  intro i
  by_cases h : l=r i <;> simp [eqScore,bit,h,eq_comm]

def middle (e : P × Q) :=
  bit (t.1 (.inl e.1) = t.1 (.inr e.2))+bit (t.2 (.inl e.1) = t.2 (.inr e.2))-1

omit [Fintype P] [Fintype Q] in
lemma middle_err (e : P × Q) : -(1:ℝ)*middle t e ≤ miss t e := by
  by_cases a : hit t.1 e <;> by_cases c : hit t.2 e <;>
    unfold hit at * <;> norm_num [middle,miss,hit,bit,a,c]

lemma first_err (x : P) (q : Q) : ∃ y : ℝ,
    -w₁ G t x q ≤ y + loss₁ G π t (x,q) ∧ y^2 ≤ 2*distSq G π t (x,q) := by
  let f (r : PartitionBits (P ⊕ Q)) := discrepancy G π r (x,q) (r (.inl x))
  refine ⟨-(f t.1+f t.2),?_,by rw [neg_sq]; exact two_cells G π t _ (.inl x)⟩
  have h := (G.group π (x,q)).mono (fun j => middle_err t (x,j))
  rw [Law.scale,neg_one_mul] at h
  have eq : w₁ G t x q = f t.1 + f t.2 + (G.group π (x,q)).E (fun j => middle t (x,j)) := by
    unfold w₁ phi
    simp only [Law.sub,Law.add,Law.const,f,discrepancy,oneCell,middle]; ring
  unfold loss₁
  linarith only [h,eq]

lemma second_err (x : P) (q : Q) : ∃ y : ℝ,
    -w₂ G π t x q ≤ y + loss₂ G t (x,q) ∧ y^2 ≤ 2*distSq G π t (x,q) := by
  let f (r : PartitionBits (P ⊕ Q)) := discrepancy G π r (x,q) (r (.inr q))
  refine ⟨f t.1+f t.2,?_,two_cells G π t _ (.inr q)⟩
  have h := (G.points q).mono (fun j => middle_err t (j,q))
  rw [Law.scale,neg_one_mul] at h
  have eq : w₂ G π t x q = -(f t.1 + f t.2) + (G.points q).E (fun j => middle t (j,q)) := by
    have e (r : PartitionBits (P ⊕ Q)) (j : P) :
        bit (r (.inl j)=r (.inr q)) = bit (r (.inr q)=r (.inl j)) := by rw [eq_comm (a := r (.inl j))]
    simp only [w₂,Law.sub,Law.add,Law.const,f,discrepancy,oneCell,middle,e]; ring
  unfold loss₂
  linarith only [h,eq]

end RichCircles.Quant.Neg
end
