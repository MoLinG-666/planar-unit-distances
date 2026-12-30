module
public import ActualTails

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk Finset Filter GridPatterns
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {π : Partition Q} {p : Params}


namespace Edge
variable {T : Type} [Fintype T]
def code (x : T) := ((Fintype.equivFin T) x).val
lemma code_eq (x y : T) : code x = code y ↔ x=y :=
  Fin.val_injective.eq_iff.trans (Fintype.equivFin T).injective.eq_iff

def hit (l : P ⊕ Q → T) (e : P × Q) := l (.inl e.1) = l (.inr e.2)
def bad (r c : P ⊕ Q → T) (Y : P × Q → Prop) (e : P × Q) :=
  ¬ ((hit r e ↔ Y e) ∧ (hit c e ↔ ¬ Y e))
def failure (G : Graph P Q) (r c : P ⊕ Q → T) (Y : P × Q → Prop) :=
  G.inc.E fun e => bit (bad r c Y e)
def bothHit (r c : P ⊕ Q → T) (i j : P ⊕ Q) := bit (r i = r j ∧ c i = c j)
def opp (Y : P × Q → Prop) (e f : P × Q) := bit (¬(Y e ↔ Y f))
def firstZ (G : Graph P Q) (r c : P ⊕ Q → T) :=
  G.κ.E fun q => (G.points q).E fun x => (G.points q).E fun y =>
    bothHit r c (.inl x) (.inl y)
def firstD (G : Graph P Q) (Y : P × Q → Prop) :=
  G.κ.E fun q => (G.points q).E fun x => (G.points q).E fun y =>
    opp Y (x,q) (y,q)
def rate (G : Graph P Q) (Y : P × Q → Prop) (q : Q) :=
  (G.points q).E fun x => bit (Y (x,q))

variable (G : Graph P Q) (r c : P ⊕ Q → T) (Y : P × Q → Prop)
def star (A : Q → Prop) : Star where
  Q := Q
  P := P
  q := toMass G.κ
  p q := toMass (G.points q)
  unit := toMass_unit _
  norm _ := toMass_unit _
  label _ x := code (c (.inl x))
  other _ x := code (r (.inl x))
  own q := code (c (.inr q))
  alt q := code (r (.inr q))
  one q x := Y (x,q)
  pred := A
  labels := univ.image (code (T := T))
  listed _ _ := mem_image_of_mem _ (mem_univ _)
  listed' _ := mem_image_of_mem _ (mem_univ _)

lemma starMass (A : Q → Prop) (j : ℕ) :
    (star G r c Y A).size j = mass G (fun x => code (c (.inl x)) = j)
      (fun q => ¬ A q ∧ code (c (.inr q)) = j) := by
  rw [mass,G.byCenter]
  simp only [star,Star.size,Star.edge,toMass_E]

omit [Fintype T] in
lemma fail0 : 0 ≤ failure G r c Y := G.inc.nonneg fun _ => bit_nn _

variable {G}
lemma oriented (b : Expansion G p) (A : Q → Prop) (f : ℝ)
    (h1 : ∀ q, (if A q then 1-rate G Y q else rate G Y q) ≤ 1/2)
    (h2 : G.κ.E (fun q => bit (A q)) ≤ 1/2)
    (h3 : f ≤ G.inc.E (fun e => bit (Y e))) :
    Nonempty (Mark p.H f (failure G r c Y) (firstD G Y) (firstZ G r c)) := by
  let S := star G r c Y A
  have a : S.ι = failure G r c Y := by
    rw [failure,G.byCenter]
    simp only [S,star,Star.ι,Star.edge,Star.fail,toMass_E,code_eq,bad,hit]
    simp only [and_comm]
  have d : S.D = firstD G Y := by simp only [S,Star.D,star,toMass_E,firstD,opp]
  have z : S.Z = firstZ G r c := by
    simp only [S,Star.Z,star,toMass_E,firstZ,bothHit,code_eq,and_comm]
  rw [← a,← d,← z]
  have hr (q : Q) : S.rate q = rate G Y q := by simp only [S,Star.rate,star,toMass_E,rate]
  refine ⟨S.marking p.hH ?_ ?_ ?_ ?_ ?_⟩
  · intro i
    rw [Star.error,hr i]
    exact h1 i
  · simpa only [S,Star.yes,star,toMass_E] using h2
  · rw [G.byCenter] at h3
    change f ≤ (toMass G.κ).E (fun q => S.rate q)
    rw [toMass_E]
    simp_rw [hr]; exact h3
  · intro j _ h
    have ht : S.matched j = boxMass G (fun x => code (c (.inl x)) = j)
        (fun q => ¬ A q ∧ code (c (.inr q)) = j) := by
      rw [boxMass,G.byCenter]
      simp only [S,Star.matched,Star.edge,star,toMass_E]
    rw [ht,starMass]
    rw [starMass] at h
    exact b.tiny _ _ h
  · intro j _
    have ht : S.miss j = cross G (fun x => code (c (.inl x)) = j)
        (fun q => ¬ A q ∧ code (c (.inr q)) = j) := by
      rw [cross,G.byCenter]
      simp only [S,Star.miss,Star.edge,star,toMass_E]
    rw [ht,starMass]
    exact (b.binary _ _).trans (mul_le_mul_of_nonneg_right (by linarith only [p.hH])
      (G.inc.nonneg fun _ => bit_nn _))

lemma marking (b : Expansion G p) (f : ℝ)
    (h1 : f ≤ G.inc.E (fun e => bit (Y e))) (h2 : f ≤ G.inc.E (fun e => bit (¬ Y e))) :
    Nonempty (Mark p.H f (failure G r c Y) (firstD G Y) (firstZ G r c)) := by
  let A (q : Q) := 1/2 < rate G Y q
  by_cases h : G.κ.E (fun q => bit (A q)) ≤ 1/2
  · refine oriented r c Y b A f ?_ h h1
    intro i
    unfold A;split <;> linarith
  let N := fun e => ¬Y e
  have hh : failure G c r N = failure G r c Y := by
    simp only [failure,N,bad,not_not,and_comm]
  have hd : firstD G N = firstD G Y := by simp only [firstD,N,opp,not_iff_not]
  have hz : firstZ G c r = firstZ G r c := by simp only [firstZ,bothHit,and_comm]
  rw [← hh,← hd,← hz]
  apply oriented c r N b (fun q => ¬A q) f _ _ h2
  · intro i
    have e : rate G N i = 1-rate G Y i := by
      rw [rate,rate,eq_sub_iff_add_eq,← Law.add,← (G.points i).const 1]
      apply Law.congr
      intro x
      by_cases h : Y (x,i) <;> simp [N,bit,h]
    rw [e]
    unfold A;split
    · linarith
    · rename_i hh; linarith only [not_not.mp hh]
  · have hsum : G.κ.E (fun q => bit (¬A q)) + G.κ.E (fun q => bit (A q)) = 1 := by
      rw [← Law.add,← G.κ.const 1]
      apply Law.congr
      intro q
      by_cases h : A q <;> simp [bit,h]
    linarith
end Edge

end RichCircles.Cuts.Arithmetic
end
