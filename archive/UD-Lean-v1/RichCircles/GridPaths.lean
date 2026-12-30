module

public import RichCircles.GridLabels
public import RichCircles.GridBridge

/-! Local path counts on the two-coordinate labelling. The identifiers in
a triple are labels. Repeating an endpoint is a separate event. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts
open scoped Classical

structure Triple where
  x : ℕ
  y : ℕ
  z : ℕ

namespace Triple
variable (p : Triple)
def outer := bit (p.x = p.z)
def inner := (1/2)*(bit (p.x = p.y) + bit (p.z = p.y))
def score := p.outer-p.inner
def miss (j : ℕ) := bit (p.y ≠ j)
def linear (j : ℕ) := p.miss j - (bit (p.x ≠ j)+bit (p.z ≠ j))/2
def twice (j : ℕ) := bit (p.x ≠ j)*p.miss j + p.miss j*bit (p.z ≠ j)
def deleted (rep : Prop) := if rep then 0 else p.score

lemma eqScore : p.score = Walk.pathScore p.x p.y p.z := by
  simp only [Walk.pathScore,Walk.eqScore,score,inner,outer,bit,eq_comm (a := p.z) (b := p.y)]
  by_cases h : p.y = p.z <;> simp only [h,ite_true,ite_false]

lemma bitUpper (x y j : ℕ) :
    bit (x=y) ≤ 1-bit (x≠j)-bit (y≠j)+2*bit (x≠j)*bit (y≠j) := by
  unfold bit
  split_ifs <;>
    first | (exfalso; grind) | norm_num

lemma bitLower (x y j : ℕ) : 1-bit (x≠j)-bit (y≠j) ≤ bit (x=y) := by
  unfold bit
  split_ifs <;>
    first | (exfalso; grind) | norm_num

lemma path (j : ℕ) (rep : Prop) :
    p.linear j - p.twice j - bit rep*p.miss j ≤ p.deleted rep := by
  by_cases h : rep
  · rw [deleted,ite_eq_left h,bit_of h,one_mul]
    unfold linear twice
    have a := bit_nn (p.x ≠ j)
    have b := bit_nn (p.z ≠ j)
    have c : 0 ≤ p.miss j := bit_nn _
    linarith only [a,b,mul_nonneg a c,mul_nonneg c b]
  rw [deleted,ite_eq_right h,bit_not h,zero_mul,sub_zero]
  unfold score outer inner linear twice miss
  linarith only [bitUpper p.x p.y j,bitUpper p.z p.y j,bitLower p.x p.z j]

end Triple

/-- All three balances are expectations in the same fixed mixture.
The linear term vanishes by the edge marginals. -/
def makeMiss {U : Type*} (p : Mass U) (t : U → Triple) (j : ℕ) (rep : U → Prop)
    {H η τ ρ f ι l w : ℝ} (agree : l ≤ H*(f+ι)) (joint : w ≤ l)
    (small : l ≤ 2*H*τ → w ≤ η*l)
    (linear : p.E (fun u => (t u).linear j) = 0)
    (twice : p.E (fun u => (t u).twice j) = 2*w)
    (repeated : p.E (fun u => bit (rep u)*(t u).miss j) ≤ ρ*l) :
    Miss H η τ ρ f ι (p.E fun u => (t u).deleted (rep u)) where
  l := l
  w := w
  agree := agree
  joint := joint
  small := small
  linear := by
    have he := p.mono fun u => (t u).path j (rep u)
    rw [Mass.sub,Mass.sub,linear,twice] at he
    linarith only [he,repeated]

structure PairPath where
  r : Triple
  c : Triple
  y : Prop
  y' : Prop

namespace PairPath
variable (p : PairPath)
def first := bit (¬((p.r.x = p.r.y ↔ p.y) ∧ (p.c.x = p.c.y ↔ ¬p.y)))
def second := bit (¬((p.r.z = p.r.y ↔ p.y') ∧ (p.c.z = p.c.y ↔ ¬p.y')))
def opposite := bit (¬(p.y ↔ p.y'))
def both := bit (p.r.x = p.r.z ∧ p.c.x = p.c.z)

lemma compare : p.opposite ≤ p.both+1-p.r.outer-p.c.outer+p.first+p.second :=
  oppositePath _ _ _ _ _ _ _ _
    (by intro h k a; exact k (a.symm.trans h)) (by intro h k a; exact h (a.trans k))
    (by intro h k a; exact k (a.symm.trans h)) (by intro h k a; exact h (a.trans k))

lemma incident : 1-(1/2)*(p.first+p.second) ≤ p.r.inner+p.c.inner := by
  have aux (a b y : Prop) : 1 - bit (¬((a ↔ y) ∧ (b ↔ ¬y))) ≤ bit a + bit b := by
    by_cases h : a <;> by_cases k : b <;> by_cases z : y <;> norm_num [bit,h,k,z]
  unfold first second Triple.inner
  linarith only [aux (p.r.x=p.r.y) (p.c.x=p.c.y) p.y,aux (p.r.z=p.r.y) (p.c.z=p.c.y) p.y']
end PairPath

def makePairs {U : Type*} (p : Mass U) (u : U → PairPath) (unit : p.total = 1)
    {H δ f ι D₁ Z₁ : ℝ}
    (h1 : p.E (fun i => (u i).first) = ι) (h2 : p.E (fun i => (u i).second) = ι)
    (d1 : D₁ ≤ 2*p.E (fun i => (u i).opposite))
    (z1 : Z₁ ≤ 2*p.E (fun i => (u i).both)) (z0 : 0 ≤ Z₁)
    (row : -4*δ ≤ p.E (fun i => (u i).r.score))
    (col : -4*δ ≤ p.E (fun i => (u i).c.score))
    (m : Mark H f ι D₁ Z₁) :
    Pairs H δ f ι (p.E fun i => (u i).both) where
  D := p.E fun i => (u i).opposite
  D₁ := D₁
  Z₁ := Z₁
  r := p.E fun i => (u i).r.outer
  c := p.E fun i => (u i).c.outer
  a := p.E fun i => (u i).r.inner
  b := p.E fun i => (u i).c.inner
  edge := by
    have he := p.mono fun i => (u i).incident
    simp only [Mass.sub,Mass.mul,Mass.add,Mass.const,unit,h1,h2] at he
    linarith only [he]
  row := by simpa only [Triple.score,Mass.sub] using row
  col := by simpa only [Triple.score,Mass.sub] using col
  opposite := by
    have he := p.mono fun i => (u i).compare
    simp only [Mass.sub,Mass.add,Mass.const,unit,h1,h2] at he
    linarith only [he]
  firstD := d1
  firstZ := z1
  pos := z0
  marking := m
end RichCircles.Cuts
end
