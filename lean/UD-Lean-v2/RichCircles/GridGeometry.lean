module

public import RichCircles.GridSum

/-! Two complex grids. Scale z norms by R and w norms by 1/R. The
reciprocal equations become a*b=1 and r*s=1 in these units. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts
open Finset
open scoped Classical

structure Cloud where
  Q : Type
  X : Type
  ν : Mass Q
  points : Q → Mass X
  unit : ν.total = 1
  norm : ∀ q, (points q).total = 1
  a : Q → ℝ
  b : Q → ℝ
  z : Q → X → ℝ
  w : Q → X → ℝ
  r : Q → X → ℝ
  s : Q → X → ℝ
  pa : ∀ q, 0 ≤ a q
  pr : ∀ q x, 0 ≤ r q x
  ps : ∀ q x, 0 ≤ s q x
  prod : ∀ q, a q * b q = 1
  chord : ∀ q x, r q x * s q x = 1
  triZ : ∀ q x, z q x ≤ r q x + a q
  triW : ∀ q x, b q ≤ w q x + s q x
  row : Q → ℕ
  col : Q → ℕ
  rowP : Q → X → ℕ
  colP : Q → X → ℕ
  A : Finset ℕ
  B : Finset ℕ
  disk : Finset ℕ
  zNear : ∀ q x, rowP q x ∈ A → 1/2 ≤ z q x
  wNear : ∀ q x, colP q x ∈ B → w q x ≤ 2
  close : ∀ q x, rowP q x = row q → r q x ≤ 1/100
  cover : ∀ q, b q ≤ 6 → col q ∈ disk
  diskBound : ∀ q x, colP q x ∈ disk → w q x ≤ 7
  centreBound : ∀ q, col q ∈ disk → b q ≤ 7
  otherTri : ∀ q x, s q x ≤ w q x + b q

namespace Cloud
variable (c : Cloud)

/-- A centre outside the w disk cannot see both annular windows. -/
lemma separated (q : c.Q) (hq : c.col q ∉ c.disk) (x : c.X)
    (hz : c.rowP q x ∈ c.A) (hw : c.colP q x ∈ c.B) : False := by
  have hb : 6 < c.b q := lt_of_not_ge (fun h => hq (c.cover _ h))
  have ha : c.a q ≤ 1/4 := by
    linarith only [mul_le_mul_of_nonneg_left hb.le (c.pa q),c.prod q]
  have hr : 1/4 ≤ c.r q x := by linarith only [ha,c.triZ q x,c.zNear q x hz]
  have hs : 4 < c.s q x := by linarith only [hb,c.triW q x,c.wNear q x hw]
  linarith only [mul_le_mul_of_nonneg_right hr (c.ps q x),hs,c.chord q x]

/-- At every other centre its own row cell excludes the w disk. -/
lemma disjoint (q : c.Q) (hq : c.col q ∈ c.disk) (x : c.X)
    (hz : c.rowP q x = c.row q) (hw : c.colP q x ∈ c.disk) : False := by
  have hs : c.s q x ≤ 14 := by
    linarith only [c.otherTri q x,c.diskBound q x hw,c.centreBound q hq]
  linarith only [mul_le_mul_of_nonneg_right (c.close q x hz) (c.ps q x),hs,c.chord q x]

end Cloud

variable {X : Type*}
def cell (p : Mass X) (f : X → ℕ) (j : ℕ) := p.E fun x => bit (f x = j)
def cells (p : Mass X) (f : X → ℕ) (s : Finset ℕ) := p.E fun x => bit (f x ∈ s)
lemma cells_sum (p : Mass X) (f : X → ℕ) (s : Finset ℕ) :
    cells p f s = ∑ j ∈ s, cell p f j := by
  unfold cells cell Mass.E
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  congr 1
  change bit (f i ∈ s) = ∑ j ∈ s, bit (f i = j)
  by_cases h : f i ∈ s
  · rw [sum_eq_single_of_mem (f i) h (fun j _ hj => bit_not (Ne.symm hj)),bit_of h,bit_of rfl]
  · rw [bit_not h]
    symm
    apply sum_eq_zero
    intro j hj
    exact bit_not (fun he : f i = j => h (he.symm ▸ hj))

lemma transfer {Y : Type*} (p : Mass X) (q : Mass Y) (f : X → ℕ) (g : Y → ℕ)
    (s : Finset ℕ) {e K : ℝ} (he : 0 ≤ e)
    (h : ∀ j, cell p f j - cell q g j ≤ e) (hk : (s.card : ℝ) ≤ K) :
    cells p f s ≤ cells q g s + K*e := by
  rw [cells_sum,cells_sum]
  have hh := sum_le_sum (s := s) (fun j _ => h j)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hk he]

lemma bitEx {a b : Prop} (h : a → b → False) : bit a + bit b ≤ 1 := by
  by_cases ha : a
  · rw [bit_of ha,bit_not (h ha),add_zero]
  · rw [bit_not ha,zero_add]; exact bit_le _

end RichCircles.Cuts
end
