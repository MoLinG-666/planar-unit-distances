module
public import ActualJoint

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk Finset Filter GridPatterns
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {π : Partition Q} {p : Params}


namespace Layout
open Edge
variable [Field K] [NumberField K] (l : Layout G K) (π : Partition Q) (v : Index K)

lemma avgDouble (s : ℝ) :
    (gridsAt v l.Z l.U s).E (fun t => Edge.Z t.1 t.2 G π) = (l.sampler π).dual v s := by
  let m := gridsAt v l.Z l.U s
  let B := l.sampler π
  let g := fun i : B.Path => Arithmetic.both v (B.jump v i) s - 1
  have h1 : B.dual v s = 1 + experiment G π (extendByZero g) := by
    have e : B.paths.E g = experiment G π (extendByZero g) := by
      rw [show B.paths = B.joint.keep B.distinct from rfl,keep_E]
      exact l.joint π _
    rw [← e]
    unfold g Sampler.dual Sampler.repeats
    rw [Mass.sub,Mass.const]
    ring
  let F := fun i j => m.E fun t => bothHit t.1 t.2 i j
  have he (a : P ⊕ Q) : F a a = 1 := by
    simp only [F,bothHit,eq_self,and_self,bit_of trivial]
    exact gridOne _ _ _ _
  have aux (i : B.Path) (x q y : P ⊕ Q) (d : Dist v l.Z l.U x q y (B.jump v i)) :
      F x y - 1 = g i := by
    exact congrArg (· - 1) (actualBoth d s)
  have h2 : (lawT G π).E (fun t => F (src t) (dst t) - 1) = experiment G π (extendByZero g) := by
    unfold lawT experiment
    dsimp only [src,dst,Sum.elim_inl,Sum.elim_inr]
    congr 2
    · apply incCongr
      intro x q hx
      apply pointsCongr
      intro y hy
      have H : B.distinct ((x,q),(y,q)) ↔ x ≠ y := not_congr (l.sameP hx hy)
      by_cases h : x=y
      · rw [extendByZero,dite_eq_right (mt H.mp (not_not.mpr h)),h,he,sub_self]
      rw [extendByZero,dite_eq_left (H.mpr h)]
      apply aux _ _ (.inr q)
      apply distances
      · simp only [B,sampler,diff,Z,Sum.elim_inl,Sum.elim_inr,hx,ite_true]
      · simp only [B,sampler,diff,Z,Sum.elim_inl,Sum.elim_inr,hy,ite_true]
      · simpa only [B,sampler,diff,U,Sum.elim_inl,Sum.elim_inr,hx,ite_true] using l.reciprocal x q hx
      · simpa only [B,sampler,diff,U,Sum.elim_inl,Sum.elim_inr,hy,ite_true] using l.reciprocal y q hy
    · apply incCongr
      intro x q hx
      apply groupCongr π hx
      intro r hy _
      have H : B.distinct ((x,q),(x,r)) ↔ q ≠ r := not_congr (l.sameQ hx hy)
      by_cases h : q=r
      · rw [extendByZero,dite_eq_right (mt H.mp (not_not.mpr h)),h,he,sub_self]
      rw [extendByZero,dite_eq_left (H.mpr h)]
      apply aux _ _ (.inl x)
      apply revertSigns
      apply distances
      · change -l.u q - -l.z x = l.diff (x,q)
        rw [diff,ite_eq_left hx]; ring
      · change -l.u r - -l.z x = l.diff (x,r)
        rw [diff,ite_eq_left hy]; ring
      · change -l.b q - -l.w x = (l.diff (x,q))⁻¹
        simp only [diff,hx,ite_true,← l.reciprocal x q hx]; ring
      · change -l.b r - -l.w x = (l.diff (x,r))⁻¹
        simp only [diff,hy,ite_true,← l.reciprocal x r hy]; ring
  rw [Law.sub,Law.const] at h2
  unfold Edge.Z
  rw [swapLaw]
  change (lawT G π).E (fun t => F (src t) (dst t)) = B.dual v s
  rw [h1,← h2];ring
end Layout

end RichCircles.Cuts.Arithmetic
end
