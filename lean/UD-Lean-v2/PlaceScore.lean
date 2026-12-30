module
public import PlacePatterns

/-! Identification of arithmetic scores with the distinct-path scores
of the two actual experiments, in either orientation. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk GridPatterns Finset
open scoped Classical

variable {T Y : Type*}
def extendByZero {A : T → Prop} (f : Subtype A → ℝ) (i : T) :=
  if h : A i then f ⟨i,h⟩ else 0

lemma keep_E (p : Mass T) (A : T → Prop) (f : Subtype A → ℝ) :
    (p.keep A).E f = p.E (extendByZero f) := by
  have e : (p.keep A).E f = (p.keep A).E (fun i => extendByZero f i.val) :=
    (p.keep A).cong fun i => by simp [extendByZero,i.property]
  rw [e]
  unfold Mass.E Mass.keep
  dsimp
  rw [sum_subtype_eq_sum_filter (fun i => p.w i * extendByZero f i),sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : A i <;> simp [extendByZero,h]

lemma swapLaw [Fintype T] (m : Mass Y) (p : Law T) (f : Y → T → ℝ) :
    m.E (fun i => p.E (f i)) = p.E (fun x => m.E (fun i => f i x)) := by
  simp_rw [← toMass_E p]
  exact m.swap _ f

lemma off_average {X : Type*} (m : Mass Y) (x y : X) (f : Y → ℝ) :
    m.E (fun i => Walk.off x y (f i)) = Walk.off x y (m.E f) := by
  by_cases h : x = y <;> simp [Walk.off,h,Mass.const]

variable {P Q K : Type*} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q}

lemma averageDistinct (G : Graph P Q) (π : Partition Q) (m : Mass (PartitionBits (P ⊕ Q))) :
    m.E (GridPatterns.distinct G π) =
    (1/2)*(G.inc.E (fun e => (G.points e.2).E (fun y =>
      Walk.off e.1 y (m.E (testScore (.inl e.1) (.inr e.2) (.inl y))))) +
    G.inc.E (fun e => (G.group π e).E (fun r =>
      Walk.off e.2 r (m.E (testScore (.inr e.2) (.inl e.1) (.inr r)))))) := by
  unfold GridPatterns.distinct Graph.distinctScore
  rw [swapLaw m G.inc,← G.inc.add,← G.inc.scale]
  apply G.inc.congr
  intro e
  rw [Mass.mul,Mass.add,swapLaw m (G.points _),swapLaw m (G.group _ _)]
  congr 2
  · exact Law.congr _ fun y => off_average m _ _ (testScore (.inl e.1) (.inr e.2) (.inl y))
  · exact Law.congr _ fun r => off_average m _ _ (testScore (.inr e.2) (.inl e.1) (.inr r))

variable [Field K] [NumberField K]

lemma revertSigns {V : Type*} {v : Index K} {z w : V → K} {x q y : V} {j : Jump}
    (h : Dist v (-z) (-w) x q y j) : Dist v z w x q y j := by
  have e (a b : K) : (md v).ab (-a - -b) = (md v).ab (a-b) := by
    rw [show -a - -b = -(a-b) by ring,(md v).ab.map_neg]
  obtain ⟨a,b,c,d,k,f⟩ := h
  simp only [Pi.neg_apply,e] at a b c d k f
  exact ⟨a,b,c,d,k,f⟩

namespace Layout
variable (l : Layout G K) (π : Partition Q) (v : Index K)

theorem transport (m : Mass (PartitionBits (P ⊕ Q))) (f : (l.sampler π).Path → ℝ)
    (h : ∀ i x q y, Dist v l.Z l.U x q y ((l.sampler π).jump v i) →
      f i = m.E (testScore x q y)) :
    (l.sampler π).paths.E f = m.E (GridPatterns.distinct G π) := by
  rw [Sampler.paths,keep_E,joint,experiment,averageDistinct]
  congr 2
  · apply incCongr
    intro x q hx
    apply pointsCongr
    intro y hy
    have H : (l.sampler π).distinct ((x,q),(y,q)) ↔ x ≠ y :=
      not_congr (l.sameP hx hy)
    by_cases he : x = y
    · simp only [extendByZero,Walk.off,dite_eq_right (mt H.mp (not_not.mpr he)),ite_eq_left he]
    rw [extendByZero,dite_eq_left (H.mpr he),Walk.off,ite_eq_right he]
    apply h
    apply distances
    · simp only [sampler,diff,Z,Sum.elim_inl,Sum.elim_inr,hx,ite_true]
    · simp only [sampler,diff,Z,Sum.elim_inl,Sum.elim_inr,hy,ite_true]
    · simpa only [sampler,diff,U,Sum.elim_inl,Sum.elim_inr,hx,ite_true] using l.reciprocal x q hx
    · simpa only [sampler,diff,U,Sum.elim_inl,Sum.elim_inr,hy,ite_true] using l.reciprocal y q hy
  · apply incCongr
    intro x q hx
    apply groupCongr π hx
    intro r hy _
    have H : (l.sampler π).distinct ((x,q),(x,r)) ↔ q ≠ r :=
      not_congr (l.sameQ hx hy)
    by_cases he : q = r
    · simp only [extendByZero,Walk.off,dite_eq_right (mt H.mp (not_not.mpr he)),ite_eq_left he]
    rw [extendByZero,dite_eq_left (H.mpr he),Walk.off,ite_eq_right he]
    apply h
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

theorem agreement {p : Params} (a : Scale p) :
    ∀ᵐ s ∂volume,
      ((l.sampler π).place a v).row (rules a v).chart s =
        (patterns v l.Z s).E (GridPatterns.distinct G π) ∧
      ((l.sampler π).place a v).col (rules a v).chart s =
        (patterns v l.U (-s)).E (GridPatterns.distinct G π) := by
  have h : ∀ᵐ s ∂volume, ∀ (i : (l.sampler π).Path) x q y,
      Dist v l.Z l.U x q y ((l.sampler π).jump v i) →
      (rules a v).chart.R ((l.sampler π).jump v i) s = (patterns v l.Z s).E (testScore x q y) ∧
      (rules a v).chart.W ((l.sampler π).jump v i) s = (patterns v l.U (-s)).E (testScore x q y) := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun x =>
      ae_all_iff.mpr fun q => ae_all_iff.mpr fun y => ?_
    by_cases d : Dist v l.Z l.U x q y ((l.sampler π).jump v i)
    · filter_upwards [d.average a] with s hs _
      exact hs
    · exact Filter.Eventually.of_forall fun _ e => (d e).elim
  filter_upwards [h] with s hs
  exact ⟨l.transport π v _ _ (fun i x q y d => (hs i x q y d).1),
         l.transport π v _ _ (fun i x q y d => (hs i x q y d).2)⟩

end Layout
end RichCircles.Cuts.Arithmetic
end
