module

public import RichCircles.GridLocal

/-! Prediction at a centre and marks on a single grid. The points can
be indexed locally at each centre since only edge and star averages occur. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts
open Finset
open scoped Classical

structure Star where
  Q : Type
  P : Type
  q : Mass Q
  p : Q → Mass P
  unit : q.total = 1
  norm : ∀ i, (p i).total = 1
  label : Q → P → ℕ
  other : Q → P → ℕ
  own : Q → ℕ
  alt : Q → ℕ
  one : Q → P → Prop
  pred : Q → Prop
  labels : Finset ℕ
  listed : ∀ i x, label i x ∈ labels
  listed' : ∀ i, own i ∈ labels

namespace Star
variable (s : Star)
def edge (f : s.Q → s.P → ℝ) := s.q.E fun i => (s.p i).E (f i)
def rate (i : s.Q) := (s.p i).E (fun x => bit (s.one i x))
def error (i : s.Q) := if s.pred i then 1-s.rate i else s.rate i
def wrong (i : s.Q) (x : s.P) := ¬ (s.one i x ↔ s.pred i)
def fail (i : s.Q) (x : s.P) := ¬ ((s.label i x = s.own i ↔ ¬ s.one i x) ∧
  (s.other i x = s.alt i ↔ s.one i x))
def ι := s.edge fun i x => bit (s.fail i x)
def Z := s.q.E fun i => (s.p i).E fun x => (s.p i).E fun y =>
  bit (s.label i x = s.label i y ∧ s.other i x = s.other i y)
def D := s.q.E fun i => (s.p i).E fun x => (s.p i).E fun y =>
  bit (¬(s.one i x ↔ s.one i y))
def size (j : ℕ) := s.edge fun i x =>
  bit (s.label i x = j) + bit (¬s.pred i ∧ s.own i = j)
def matched (j : ℕ) := s.edge fun i x =>
  bit (s.label i x = j ∧ ¬s.pred i ∧ s.own i = j)
def miss (j : ℕ) := s.edge fun i x =>
  bit (¬(s.label i x = j ↔ (¬s.pred i ∧ s.own i = j)))
def tagged (j : ℕ) (i : s.Q) (x : s.P) :=
  s.pred i ∧ ¬s.wrong i x ∧ ¬s.fail i x ∧ s.label i x = j
def hit (j : ℕ) (i : s.Q) := (s.p i).E fun x => bit (s.tagged j i x)
def yes := s.q.E (fun i => bit (s.pred i))

lemma unitP (i : s.Q) (r : ℝ) : (s.p i).E (fun _ => r) = r := by
  rw [Mass.const,s.norm,mul_one]
lemma range (i : s.Q) : 0 ≤ s.rate i ∧ s.rate i ≤ 1 :=
  ⟨(s.p i).nn fun _ => bit_nn _,((s.p i).mono fun _ => bit_le _).trans (s.norm i).le⟩

lemma errorEq (i : s.Q) : (s.p i).E (fun x => bit (s.wrong i x)) = s.error i := by
  by_cases h : s.pred i
  · have eq (x) : bit (s.wrong i x) = 1-bit (s.one i x) := by
      by_cases k : s.one i x <;> simp [bit,wrong,h,k]
    simp only [eq,Mass.sub,s.unitP,error,h,ite_true,rate]
  · simp only [wrong,h,iff_false,not_not,error,ite_false,rate]

lemma opposite : s.q.E (fun i => 2*s.rate i*(1-s.rate i)) = s.D := by
  apply s.q.cong
  intro i
  have eq (x y) : bit (¬(s.one i x ↔ s.one i y)) =
      bit (s.one i x) + bit (s.one i y) - 2*bit (s.one i x)*bit (s.one i y) := by
    by_cases h : s.one i x <;> by_cases k : s.one i y <;> norm_num [bit,h,k]
  have e (x) : (s.p i).E (fun y => bit (¬(s.one i x ↔ s.one i y))) =
      bit (s.one i x) + s.rate i - 2*bit (s.one i x)*s.rate i := by
    simp only [eq,Mass.sub,Mass.add,Mass.mul,s.unitP,rate]
  simp_rw [e]
  rw [Mass.sub,Mass.add,s.unitP,Mass.right,Mass.mul]
  unfold rate
  ring

lemma support (j : ℕ) (i : s.Q) (h : ¬s.pred i) : s.hit j i = 0 := by
  simp [hit,tagged,bit,h,Mass.const]

lemma cell (j : ℕ) : s.q.E (fun i => s.hit j i ^ 2) ≤ s.Z := by
  apply s.q.mono
  intro i
  have pt (x y : s.P) :
      bit (s.tagged j i x)*bit (s.tagged j i y) ≤
      bit (s.label i x = s.label i y ∧ s.other i x = s.other i y) := by
    by_cases a : s.tagged j i x
    · by_cases b : s.tagged j i y
      · have aux (z) (w : s.tagged j i z) : s.other i z = s.alt i := by
          exact (not_not.mp w.2.2.1).2.mpr ((not_not.mp w.2.1).mpr w.1)
        rw [bit_of a,bit_of b,bit_of (And.intro (a.2.2.2.trans b.2.2.2.symm)
          ((aux x a).trans (aux y b).symm)),one_mul]
      · rw [bit_not b,mul_zero]; exact bit_nn _
    · rw [bit_not a,zero_mul]; exact bit_nn _
  have h := (s.p i).mono (fun x => (s.p i).mono (pt x))
  simp only [Mass.mul] at h
  rw [Mass.right] at h
  rw [sq]
  exact h

lemma disagree (j : ℕ) : s.miss j ≤ s.q.E s.error + s.ι + s.q.E (s.hit j) := by
  have pt (i : s.Q) (x : s.P) :
      bit (¬(s.label i x = j ↔ (¬s.pred i ∧ s.own i = j))) ≤
        bit (s.wrong i x) + bit (s.fail i x) + bit (s.tagged j i x) := by
    have a := bit_nn (s.wrong i x)
    have b := bit_nn (s.fail i x)
    have c := bit_nn (s.tagged j i x)
    by_cases h : s.wrong i x
    · rw [bit_of h]; exact (bit_le _).trans (by linarith)
    by_cases k : s.fail i x
    · rw [bit_of k]; exact (bit_le _).trans (by linarith)
    by_cases w : s.tagged j i x
    · rw [bit_of w]; exact (bit_le _).trans (by linarith)
    have eq : s.label i x = j ↔ (¬s.pred i ∧ s.own i = j) := by
      unfold tagged wrong fail at *
      grind
    rw [bit_not (not_not.mpr eq)]; linarith
  have h := s.q.mono fun i => (s.p i).mono (pt i)
  simp only [Mass.add,s.errorEq] at h
  exact h
end Star
end RichCircles.Cuts
end
