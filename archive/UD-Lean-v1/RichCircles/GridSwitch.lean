module

public import RichCircles.GridClip

/-! A path has two incident orders a,b and outer thresholds u,d.
The switch estimate is valid for every real t, including endpoints. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts
open Walk

def tent (u d t : ℝ) := max 0 (min (t-d) (u-t))

/-- The order form of the triangle inequality can also be obtained
directly from |p| ≤ exp(c) max(|p-q|,|q|), with a≤b. -/
theorem orderTriangle {a b u c : ℝ} (hc : 0 ≤ c)
    (hp : Real.exp (-a) ≤ Real.exp c * max (Real.exp (-u)) (Real.exp (-b)))
    (hq : Real.exp (-b) ≤ Real.exp c * max (Real.exp (-u)) (Real.exp (-a))) :
    min u ((a+b)/2) ≤ min a b + c := by
  have aux {x y : ℝ} (h : Real.exp (-x) ≤ Real.exp c * max (Real.exp (-u)) (Real.exp (-y))) :
      u ≤ x+c ∨ y ≤ x+c := by
    rw [mul_max_of_nonneg _ _ (Real.exp_pos c).le,← Real.exp_add,← Real.exp_add,
      le_max_iff,Real.exp_le_exp,Real.exp_le_exp] at h
    rcases h with h|h
    · left; linarith
    · right; linarith
  rw [← min_add_add_right]
  apply le_min
  · rcases aux hp with h|h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  · rcases aux hq with h|h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)

theorem idealSwitch {a b u d c : ℝ} (hs : u+d = a+b) (hc : 0 ≤ c)
    (ht : min u ((a+b)/2) ≤ min a b + c) (t : ℝ) :
    min t u + min t d + tent u d t ≤ min t a + min t b + c := by
  have h1 := min_le_left t u
  have h2 := min_le_right t u
  have h3 := min_le_left t d
  have h4 := min_le_right t d
  have hz : min t u + min t d + tent u d t ≤ 2*t ∧
      min t u + min t d + tent u d t ≤ a+b ∧
      min t u + min t d + tent u d t ≤ t + min u ((a+b)/2) := by
    unfold tent
    rcases le_total (min (t-d) (u-t)) 0 with h|h
    · rw [max_eq_left h]
      refine ⟨by linarith,by linarith,?_⟩
      rcases le_total u ((a+b)/2) with he|he
      · rw [min_eq_left he]; linarith
      · rw [min_eq_right he]; linarith
    · rw [max_eq_right h]
      have h5 := min_le_left (t-d) (u-t)
      have h6 := min_le_right (t-d) (u-t)
      rw [min_eq_right (show (a+b)/2 ≤ u by linarith)]
      exact ⟨by linarith,by linarith,by linarith⟩
  have ha := min_le_left a b
  have hb := min_le_right a b
  rcases le_total t a with h|h <;> rcases le_total t b with k|k <;>
    first | (rw [min_eq_left h,min_eq_left k]; linarith)
          | (rw [min_eq_left h,min_eq_right k]; linarith)
          | (rw [min_eq_right h,min_eq_left k]; linarith)
          | (rw [min_eq_right h,min_eq_right k]; linarith)

structure Jump where
  a : ℝ
  b : ℝ
  u : ℝ
  d : ℝ
  c : ℝ
  balance : u+d = a+b
  nonneg : 0 ≤ c
  triangle : min u ((a+b)/2) ≤ min a b + c

namespace Jump
variable (j : Jump) (k : Kernel)
def base := j.u - (j.a+j.b)/2
def gain (t : ℝ) := tent j.u j.d t
def extra (t : ℝ) := k.r t j.u + k.c t j.d -
  ((k.r t j.a + k.c t j.a) + (k.r t j.b + k.c t j.b))/2
def score (t : ℝ) := j.base + j.extra k t

theorem uniform (t : ℝ) :
    j.score k t + j.gain t ≤ j.base + (j.c + 4*k.cost) := by
  unfold score extra gain
  linarith only [idealSwitch j.balance j.nonneg j.triangle t,
    (abs_le.mp (k.rn t j.u)).2,(abs_le.mp (k.cn t j.d)).2,
    (abs_le.mp (k.rn t j.a)).1,(abs_le.mp (k.cn t j.a)).1,
    (abs_le.mp (k.rn t j.b)).1,(abs_le.mp (k.cn t j.b)).1]

theorem left (t : ℝ) (ha : t+k.width ≤ j.a) (hb : t+k.width ≤ j.b) :
    j.score k t ≤ j.base + 2*k.tail := by
  unfold score extra
  linarith only [(k.ru t j.u).1,(k.cu t j.d).1,k.left t j.a ha,k.left t j.b hb]

theorem right (t : ℝ) (ha : j.a+k.width ≤ t) (hb : j.b+k.width ≤ t) :
    j.score k t ≤ j.base + 2*k.tail := by
  unfold score extra
  linarith only [(k.ru t j.u).2,(k.cu t j.d).2,k.right t j.a ha,k.right t j.b hb,j.balance]
end Jump
end RichCircles.Cuts
end
