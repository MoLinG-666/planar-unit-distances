module
public import ActualCloud

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk Finset Filter GridPatterns
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {π : Partition Q} {p : Params}


open NumberField Mesh
open Real (exp log)
namespace Layout
variable [Field K] [NumberField K] {l : Layout G K} {v : InfinitePlace K}
variable {m M : ℝ} {r c : PartitionBits (P ⊕ Q)}

def lossAt (G : Graph P Q) (π : Partition Q) (t : PartitionBits (P ⊕ Q)) (e : P × Q) (i : Q) :=
  ∑ j, (freq (G.points i) (fun x => t (.inl x)) j -
        freq (G.group π e) (fun q => t (.inr q)) j)^2

namespace ChartsAt
variable {x : P} {q : Q} (π : Partition Q) (d : l.ChartsAt v m M r c) (h : G.edge x q)
abbrev ids (P Q : Type) [Fintype P] [Fintype Q] :=
  univ.image (Mesh.key (V := P ⊕ Q))

omit [Nonempty P] in
lemma comp (t : PartitionBits (P ⊕ Q)) (i : Q) :
    (∑ j ∈ ids P Q, (Cuts.cell (toMass (G.group π (x,q)))
        (fun b => Mesh.key (t (.inr (centerOf h b)))) j -
        Cuts.cell (toMass (G.points (centerOf h i)))
        (fun y => Mesh.key (t (.inl (pointOf h i y)))) j)^2) =
      lossAt G π t (x,q) (centerOf h i) := by
  unfold ids lossAt
  rw [sum_image (fun _ _ _ _ e => (key_eq _ _).mp e)]
  apply sum_congr rfl
  intro j _
  simp only [Cuts.cell,toMass_E,key_eq]
  have e1 : (G.group π (x,q)).E (fun b => bit (t (.inr (centerOf h b))=j)) =
      freq (G.group π (x,q)) (fun b => t (.inr b)) j := by
    apply groupCongr π h
    intro b hb _
    rw [centerOf,ite_eq_left hb];rfl
  have e2 : (G.points (centerOf h i)).E (fun y => bit (t (.inl (pointOf h i y))=j)) =
      freq (G.points (centerOf h i)) (fun y => t (.inl y)) j := by
    apply pointsCongr
    intro y hy
    rw [pointOf,ite_eq_left hy];rfl
  rw [e1,e2]; ring

omit [Nonempty P] in
lemma noId {X : Type} (s : Mass X) (u : X → (P ⊕ Q → Bool)) (j : ℕ)
    (hj : j ∉ ids P Q) : Cuts.cell s (fun x => Mesh.key (u x)) j = 0 := by
  have h (x : X) : Mesh.key (u x) ≠ j := fun e => hj (mem_image.mpr ⟨_,mem_univ _,e⟩)
  simp only [Cuts.cell,bit_not (h _),Mass.const,zero_mul]

lemma regionCover {V : Type} [Fintype V] {t : ℝ} {z : V → ℂ} {i : PartitionBits V}
    (a : Fine z t i) (x : V) (F : V → Prop) (D : ℝ) (u : ∀ y, F y → distAt z t y x ≤ D) :
    ((region i F).card : ℝ) ≤ Mesh.count D :=
  a.cover D x _ (fun y hy => u y (mem_filter.mp hy).2)

def sample : Sample (Mesh.count (diameterCap M)) := by
  apply (cloud π d h).sample (ids P Q) (ids P Q)
  · intro i j hj
    unfold Cloud.dr
    erw [noId (P := P) (Q := Q) _ (fun b => r (.inr (centerOf h b))) j hj,
      noId _ (fun y => r (.inl (pointOf h i y))) j hj,sub_self]
  · intro i j hj
    unfold Cloud.dc
    erw [noId (P := P) (Q := Q) _ (fun b => c (.inr (centerOf h b))) j hj,
      noId _ (fun y => c (.inl (pointOf h i y))) j hj,sub_self]
  · exact Mesh.count1 _
  · apply regionCover d.z (.inl x)
    intro y hy
    exact hy.2
  · apply regionCover d.w (.inl x)
    intro y hy
    exact hy.trans (by unfold diameterCap;linarith only [Real.exp_pos (16*M)])
  · apply regionCover d.w (.inl x)
    intro y hy
    exact hy.trans (by unfold diameterCap;linarith only [Real.exp_pos (16*M)])

omit [Nonempty P] in
theorem cost : (sample π d h).cost = (G.group π (x,q)).E (fun i =>
    lossAt G π r (x,q) i + lossAt G π c (x,q) i) := by
  unfold sample
  erw [Cloud.sampleCost]
  change (toMass (G.group π (x,q))).E _ = _
  erw [toMass_E]
  apply groupCongr π h
  intro i hi _
  have hr := comp π h r i
  have hc := comp π h c i
  have e : centerOf h i = i := ite_eq_left hi
  exact (congrArg₂ (·+·) hr hc).trans (by rw [e])
end ChartsAt
end Layout

end RichCircles.Cuts.Arithmetic
end
