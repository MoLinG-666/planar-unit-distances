module
public import ActualPairs

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk Finset Filter GridPatterns
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {π : Partition Q} {p : Params}


namespace Edge
variable {T U : Type}
def parallel (m : Mass T) (n : Mass U) : Mass (T × U) where
  set := m.set ×ˢ n.set
  w x := m.w x.1 * n.w x.2
  pos _ := mul_nonneg (m.pos _) (n.pos _)
lemma parE (m : Mass T) (n : Mass U) (f : T × U → ℝ) :
    (parallel m n).E f = m.E (fun x => n.E fun y => f (x,y)) := by
  simp only [Mass.E,parallel,sum_product,mul_sum,mul_assoc]
lemma bitAnd (a b : Prop) : bit (a ∧ b) = bit a * bit b := by
  by_cases h : a <;> simp [bit,h]
lemma neg (a : Prop) : bit (¬a) = 1 - bit a := by
  by_cases h : a <;> simp [bit,h]
lemma parHit (m : Mass T) (n : Mass U) (A : T → Prop) (B : U → Prop) :
    (parallel m n).E (fun i => bit (A i.1 ∧ B i.2)) =
    m.E (fun i => bit (A i)) * n.E (fun j => bit (B j)) := by
  simp only [parE,bitAnd,Mass.mul,Mass.right]
lemma correctness (m : Mass T) (h : m.total = 1) (A : T → Prop) (b : Prop) :
    m.E (fun i => bit (A i ↔ b)) = 1 - |m.E (fun i => bit (A i)) - bit b| := by
  by_cases hb : b
  · have ha := m.mono (g := fun _ => 1) (fun i => bit_le (A i))
    rw [Mass.const,h,mul_one] at ha
    simp only [hb,iff_true,bit_of trivial,abs_of_nonpos (sub_nonpos.mpr ha)]
    ring
  · simp only [hb,iff_false,neg,Mass.sub,Mass.const,h,mul_one,bit_not (not_false),sub_zero,
      abs_of_nonneg (m.nn (f := fun i => bit (A i)) fun _ => bit_nn _)]

variable [Field K] [NumberField K] {V : Type} [Fintype V]
def gridsAt (v : Index K) (z w : V → K) (s : ℝ) := parallel (patterns v z s) (patterns v w (-s))
lemma gridOne (v : Index K) (z w : V → K) (s : ℝ) : (gridsAt v z w s).total = 1 := by
  rw [Mass.total,gridsAt,parE,Mass.const,patterns_one,mul_one,Mass.const,patterns_one,mul_one]

open Squares NumberField
lemma agreeOrd (v : InfinitePlace K) (z : V → K) (s : ℝ) (x y : V) :
    (patterns (.inl v) z s).E (fun t => bit (t x=t y)) =
      probability (v.embedding ∘ z) s x y := by
  rw [patterns,Mass.push_E,expectation frames _ (levelMeas _ _)]
  simp only [Set.rangeFactorization,encoded,recover]
  exact probBit frames (hitsMeas _ _ _ _)

lemma actualBoth {v : Index K} {z w : V → K} {x q y : V} {j : Jump}
    (D : Dist v z w x q y j) (s : ℝ) :
    (gridsAt v z w s).E (fun t => bit (t.1 x=t.1 y ∧ t.2 x=t.2 y)) =
      Arithmetic.both v j s := by
  cases v with
  | inr v =>
    simp only [gridsAt,parE,patterns,pure_E]
    exact D.double s
  | inl v =>
    rw [gridsAt,parHit _ _ (fun t : PartitionBits V => t x=t y) (fun t : PartitionBits V => t x=t y),
      agreeOrd,agreeOrd,rowEq _ D.embedded.zu,colEq _ D.embedded.wd]
    rfl

end Edge

namespace Layout
open Edge NumberField
variable [Field K] [NumberField K] (l : Layout G K) (π : Partition Q) (v : Index K)

def Y (s : ℝ) (e : P × Q) := s < (l.sampler π).order v e

theorem avgFailure (a : Scale p) : ∀ᵐ s ∂volume,
    (gridsAt v l.Z l.U s).E (fun t => Edge.failure G t.1 t.2 (l.Y π v s)) =
      (l.sampler π).fail a v s := by
  cases v with
  | inr v =>
    filter_upwards [l.finiteFailure π a v] with s hs
    rw [← hs]
    simp only [gridsAt,parE,patterns,pure_E,Edge.failure]
    apply incCongr
    intro x q h
    simp only [bad,hit,consistent,Y,Sampler.order,sampler,diff,h,ite_true]
    rfl
  | inl v =>
    apply Eventually.of_forall
    intro s
    let m := patterns (.inl v) l.Z s
    let n := patterns (.inl v) l.U (-s)
    rw [Sampler.edgeAverage,uniformEdge]
    unfold Edge.failure
    rw [swapLaw]
    apply incCongr
    intro x q h
    let t := (l.sampler π).order (.inl v) (x,q)
    have hp : 0 < v (l.z x-l.u q) := v.val.pos (l.nz _ _ h)
    have hz : ‖(v.embedding ∘ l.Z) (.inl x) - (v.embedding ∘ l.Z) (.inr q)‖ = Real.exp (-t) := by
      change ‖v.embedding (l.z x)-v.embedding (l.u q)‖ = Real.exp (- -Real.log (v (l.diff (x,q))))
      rw [← map_sub,InfinitePlace.norm_embedding_eq,neg_neg]
      simp only [diff,h,ite_true,Real.exp_log hp]
    have hw : ‖(v.embedding ∘ l.U) (.inl x) - (v.embedding ∘ l.U) (.inr q)‖ = Real.exp t := by
      change ‖v.embedding (l.w x)-v.embedding (l.b q)‖ = Real.exp (-Real.log (v (l.diff (x,q))))
      rw [← map_sub,InfinitePlace.norm_embedding_eq,l.reciprocal x q h,Real.exp_neg]
      simp only [diff,h,ite_true,Real.exp_log hp]
      exact map_inv₀ v.val _
    let R := fun i : PartitionBits (P ⊕ Q) => i (.inl x) = i (.inr q)
    have er : m.E (fun i => bit (R i)) = Squares.R t s := (agreeOrd _ _ _ _ _).trans (Squares.rowEq _ hz s)
    have ec : n.E (fun i => bit (R i)) = Squares.W t s := (agreeOrd _ _ _ _ _).trans (Squares.colEq _ hw s)
    change (parallel m n).E (fun i => bit (¬((R i.1 ↔ s<t) ∧ (R i.2 ↔ ¬s<t)))) = Squares.failure t s
    simp only [neg ((R _ ↔ s<t) ∧ _),Mass.sub,Mass.const,show (parallel m n).total = 1 from gridOne _ _ _ _,mul_one]
    rw [parHit m n (fun i => R i ↔ s<t) (fun i => R i ↔ ¬s<t),
      correctness m (patterns_one _ _ _) R,correctness n (patterns_one _ _ _) R,er,ec,neg]
    rfl
end Layout

end RichCircles.Cuts.Arithmetic
end
