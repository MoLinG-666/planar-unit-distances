module

public import RichCircles.GridDouble

/-! Centred single-pair tests. Their primitives, not the switched path
inequality, are the interface with the distribution of a random grid. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts
open MeasureTheory Set

def below (t : ℝ) (f : ℝ → ℝ) := (Iio t).indicator f
def choose (t : ℝ) (r c : ℝ → ℝ) (s : ℝ) := if s < t then r s else c s
def delta (a b s : ℝ) := bit (s < a) - bit (s < b)

lemma stepPositive {a b : ℝ} (h : b ≤ a) :
    delta a b = (Ico b a).indicator (fun _ => (1:ℝ)) := by
  funext s
  by_cases k : s < b
  · rw [indicator_of_notMem (show s ∉ Ico b a from fun w => not_le.mpr k w.1)]
    simp [delta,bit,k,k.trans_le h]
  by_cases m : s < a
  · rw [indicator_of_mem (show s ∈ Ico b a from ⟨le_of_not_gt k,m⟩)]
    simp [delta,bit,k,m]
  · rw [indicator_of_notMem (show s ∉ Ico b a from fun w => m w.2)]
    simp [delta,bit,k,m]

lemma stepIntegral (a b : ℝ) : Integrable (delta a b) ∧ (∫ s, delta a b s) = a-b := by
  have pos (x y : ℝ) (h : y ≤ x) :
      Integrable (delta x y) ∧ (∫ s, delta x y s) = x-y := by
    rw [stepPositive h]
    constructor
    · exact (integrable_indicator_iff measurableSet_Ico).mpr
        (integrableOn_const (measure_mono Ico_subset_Icc_self |>.trans_lt measure_Icc_lt_top).ne)
    · rw [integral_indicator measurableSet_Ico,setIntegral_const,Real.volume_real_Ico,
        smul_eq_mul,mul_one,max_eq_left (sub_nonneg.mpr h)]
  rcases le_total b a with h|h
  · exact pos a b h
  · rw [show delta a b = fun s => -delta b a s by funext s; unfold delta; ring]
    exact ⟨(pos b a h).1.neg, by rw [integral_neg,(pos b a h).2]; ring⟩

lemma belowDelta (a b t : ℝ) : below t (delta a b) = delta (min t a) (min t b) := by
  funext s
  by_cases h : s < t
  · simp [below,delta,bit,h,lt_min_iff]
  · simp [below,delta,bit,h,lt_min_iff]

/-- At each single-pair order subtract the test at order zero. The
complementary column test has the same convention as the row test. -/
structure Primitive (K : ℝ → ℝ → ℝ) where
  test : ℝ → ℝ → ℝ
  int : ∀ a, Integrable (test a)
  full : ∀ a, (∫ s, test a s) = a
  cut : ∀ t a, (∫ s, below t (test a) s) = K t a - K t 0

def ideal : Primitive min where
  test a := delta a 0
  int a := (stepIntegral a 0).1
  full a := by rw [(stepIntegral a 0).2,sub_zero]
  cut t a := by rw [belowDelta,(stepIntegral _ _).2]

namespace Primitive
variable {K : ℝ → ℝ → ℝ} (u : Primitive K)
def tri (x a b s : ℝ) := u.test x s - (1/2)*(u.test a s + u.test b s)

lemma triInt (x a b : ℝ) : Integrable (u.tri x a b) :=
  (u.int x).sub (((u.int a).add (u.int b)).const_mul _)

lemma triFull (x a b : ℝ) : (∫ s, u.tri x a b s) = x - (a+b)/2 := by
  unfold tri
  erw [integral_sub (u.int x) (((u.int a).add (u.int b)).const_mul _),integral_const_mul,
    integral_add (u.int a) (u.int b),u.full,u.full,u.full]
  ring

lemma triCut (t x a b : ℝ) :
    (∫ s, below t (u.tri x a b) s) = K t x - (K t a + K t b)/2 := by
  have hi (y : ℝ) : Integrable (below t (u.test y)) := (u.int y).indicator measurableSet_Iio
  have eq : below t (u.tri x a b) = fun s => below t (u.test x) s -
      (1/2)*(below t (u.test a) s + below t (u.test b) s) := by
    funext s; by_cases h : s < t <;> simp [below,tri,h]
  erw [eq,integral_sub (hi x) (((hi a).add (hi b)).const_mul _),integral_const_mul,
    integral_add (hi a) (hi b),u.cut,u.cut,u.cut]
  ring
end Primitive

structure Charts (k : Kernel) where
  row : Primitive k.r
  col : Primitive k.c

namespace Charts
variable {k : Kernel} (C : Charts k) (j : Jump)
def R := C.row.tri j.u j.a j.b
def W (s : ℝ) := -C.col.tri j.d j.a j.b s

theorem single (t : ℝ) : Integrable (choose t (C.R j) (C.W j)) ∧
    (∫ s, choose t (C.R j) (C.W j) s) = j.score k t := by
  have h1 := C.row.triInt j.u j.a j.b
  have h2 := C.col.triInt j.d j.a j.b
  have e : choose t (C.R j) (C.W j) = fun s => -C.col.tri j.d j.a j.b s +
      (below t (C.row.tri j.u j.a j.b) s + below t (C.col.tri j.d j.a j.b) s) := by
    funext s
    by_cases h : s < t <;> simp [choose,below,R,W,h]
  rw [e]
  have h3 : Integrable (below t (C.row.tri j.u j.a j.b)) := h1.indicator measurableSet_Iio
  have h4 : Integrable (below t (C.col.tri j.d j.a j.b)) := h2.indicator measurableSet_Iio
  refine ⟨h2.neg.add (h3.add h4),?_⟩
  erw [integral_add h2.neg (h3.add h4),integral_add h3 h4,integral_neg,
    C.col.triFull,C.row.triCut,C.col.triCut]
  unfold Jump.score Jump.base Jump.extra
  linarith only [j.balance]
end Charts

namespace Place
variable {X : Type*} (p : Place X) (C : Charts p.k)
def row (s : ℝ) := p.law.E fun i => C.R (p.jump i) s
def col (s : ℝ) := p.law.E fun i => C.W (p.jump i) s

theorem switched (t : ℝ) : Integrable (choose t (p.row C) (p.col C)) ∧
    (∫ s, choose t (p.row C) (p.col C) s) = p.score t := by
  let F := fun i => choose t (C.R (p.jump i)) (C.W (p.jump i))
  have hi (i) : Integrable (F i) := (C.single _ t).1
  have he : choose t (p.row C) (p.col C) = fun s => p.law.E fun i => F i s := by
    funext s; by_cases h : s < t <;> simp [choose,h,F,row,col]
  rw [he]
  refine ⟨p.law.integrable F hi,?_⟩
  rw [p.law.integral F hi]
  exact p.law.cong fun i => (C.single _ t).2
end Place
end RichCircles.Cuts
end
