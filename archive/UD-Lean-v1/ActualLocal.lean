module
public import ActualDual

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk Finset Filter GridPatterns
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {π : Partition Q} {p : Params}


open Edge
namespace Edge
lemma miss (h : Ready G p π) (b : Expansion G p) (i : PartitionBits (P ⊕ Q))
    (f ι : ℝ) (hh : G.inc.E (fun e => bit (¬hit i e)) ≤ f+ι) :
    Nonempty (Miss p.H p.η p.τ p.ρ f ι (GridPatterns.distinct G π i)) := by
  let u := fun x => i (.inl x)
  let v := fun q => i (.inr q)
  obtain ⟨j,hj⟩ := b.agreement u v
  let U := fun x => u x ≠ j
  let V := fun q => v q ≠ j
  exact ⟨mass G U V,boxMass G U V,hj.trans (mul_le_mul_of_nonneg_left hh
      (by linarith only [p.hH])),rect_le G U V,b.small U V,tails G π u v j h.rate⟩
end Edge
namespace Layout
variable [Field K] [NumberField K] (l : Layout G K) (π : Partition Q) (v : Index K)

lemma marginals (s : ℝ) :
    G.inc.E (fun e => bit (l.Y π v s e)) = above ((l.sampler π).ord v) s ∧
    G.inc.E (fun e => bit (¬l.Y π v s e)) = cdf ((l.sampler π).ord v) s := by
  simp only [Y,above,cdf,Sampler.ord,Mass.push_E,l.uniformEdge,not_lt,and_self]

lemma markLevel (h : Ready G p π) (b : Expansion G p) (a : Scale p) :
    ∀ᵐ s ∂volume, Nonempty (Inside p ((l.sampler π).fraction v s)
      ((l.sampler π).fail a v s) ((l.sampler π).dual v s)) := by
  filter_upwards [l.avgFailure π v a] with s hs
  let R := gridsAt v l.Z l.U s
  let F := fun t : Joint (P ⊕ Q) => Edge.failure G t.1 t.2 (l.Y π v s)
  let D := fun t : Joint (P ⊕ Q) => Edge.Z t.1 t.2 G π
  refine ⟨Joint (P ⊕ Q),R,gridOne _ _ _ _,F,D,fun _ => fail0 _ _ _ _,hs,l.avgDouble π v s,?_⟩
  intro t
  refine Classical.choice (pairs t.1 t.2 (l.Y π v s) h b _ ?_ ?_)
  · rw [(l.marginals π v s).1]; exact min_le_left _ _
  · rw [(l.marginals π v s).2]; exact min_le_right _ _

lemma tailLevel (h : Ready G p π) (b : Expansion G p) (a : Scale p) :
    ∀ᵐ s ∂volume, ¬((l.sampler π).place a v).center s →
      Nonempty (Outside p ((l.sampler π).fraction v s) ((l.sampler π).fail a v s)
        (if s < ((l.sampler π).place a v).L then ((l.sampler π).place a v).row (rules a v).chart s
          else ((l.sampler π).place a v).col (rules a v).chart s)) := by
  filter_upwards [l.avgFailure π v a,l.agreement π v a] with s hs ha off
  let B := l.sampler π
  let q := B.core a v
  let A := B.place a v
  let R := gridsAt v l.Z l.U s
  let Y := l.Y π v s
  let F := fun t : Joint (P ⊕ Q) => Edge.failure G t.1 t.2 Y
  let L := fun t : Joint (P ⊕ Q) => if s < A.L then t.1 else t.2
  let d := fun t => GridPatterns.distinct G π (L t)
  have hd : R.E d = (if s < A.L then A.row (rules a v).chart s else A.col (rules a v).chart s) := by
    by_cases h : s < A.L
    · rw [ite_eq_left h,ha.1]
      simp only [R,d,L,h,ite_true,gridsAt,parE,Mass.const,patterns_one,mul_one]
    · rw [ite_eq_right h,ha.2]
      simp only [R,d,L,h,ite_false,gridsAt,parE,Mass.const,patterns_one,mul_one]
  refine ⟨Joint (P ⊕ Q),R,gridOne _ _ _ _,F,d,fun _ => fail0 _ _ _ _,hs,hd,?_⟩
  intro t
  apply Classical.choice
  apply miss h b (L t)
  have hc := complement (B.ord_one v) s
  have hl : A.L ≤ q.m := (sub_le_self _ (rules a v).width0).trans q.lm
  have hr : q.m ≤ A.R := q.mr.trans (le_add_of_nonneg_right (rules a v).width0)
  by_cases hi : s < A.L
  · have u := mt (q.median s).mp (not_le.mpr (hi.trans_le hl))
    have he : B.fraction v s = G.inc.E (fun e => bit (¬Y e)) := by
      rw [(l.marginals π v s).2]
      exact min_eq_right (by linarith only [u,hc])
    rw [he]
    unfold F Edge.failure
    rw [← Law.add]
    apply Law.mono
    intro e
    rw [show L t = t.1 from ite_eq_left hi]
    by_cases he : bad t.1 t.2 Y e
    · rw [bit_of he];exact (bit_le _).trans (le_add_of_nonneg_left (bit_nn _))
    rw [bit_not he,add_zero,(not_not.mp he).1]
  · have u := (q.median s).mpr (hr.trans (le_of_not_ge (fun k => off ⟨le_of_not_gt hi,k⟩)))
    have he : B.fraction v s = G.inc.E (fun e => bit (Y e)) := by
      rw [(l.marginals π v s).1]
      exact min_eq_left (by linarith only [u,hc])
    rw [he]
    unfold F Edge.failure
    rw [← Law.add]
    apply Law.mono
    intro e
    rw [show L t = t.2 from ite_eq_right hi]
    by_cases he : bad t.1 t.2 Y e
    · rw [bit_of he];exact (bit_le _).trans (le_add_of_nonneg_left (bit_nn _))
    rw [bit_not he,add_zero,(not_not.mp he).2,not_not]

theorem localData (h : Ready G p π) (b : Expansion G p) (a : Scale p) : l.Local π a v :=
  ⟨(l.markLevel π v h b a).mono fun _ hs _ => hs,l.tailLevel π v h b a⟩
end Layout

end RichCircles.Cuts.Arithmetic
end
