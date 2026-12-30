module

public import RichCircles.Adjoin

/-! Filter by weighted degree, with weight one on z,w and two on
every radical. Negative degree bounds are allowed for the zero element. -/
@[expose] public section
namespace RichCircles
noncomputable section
open MvPolynomial Finset

structure Weight (R : Type*) [CommRing R] where
  le : ℤ → R → Prop
  zero : ∀ d, le d 0
  one : le 0 1
  add : ∀ {d x y}, le d x → le d y → le d (x+y)
  sub : ∀ {d x y}, le d x → le d y → le d (x-y)
  mul : ∀ {d e x y}, le d x → le e y → le (d+e) (x*y)

def polyWeight : Weight Poly where
  le d p := p = 0 ∨ (p.totalDegree : ℤ) ≤ d
  zero _ := Or.inl rfl
  one := Or.inr (by simp)
  add := by
    rintro d x y (rfl|hx) hy
    · simpa using hy
    rcases hy with rfl | hy
    · simp [hx]
    right
    have h := totalDegree_add x y
    omega
  sub := by
    rintro d x y hx hy
    rcases hy with rfl | hy
    · simpa using hx
    rcases hx with rfl | hx
    · simp [hy]
    right
    have h := totalDegree_sub x y
    omega
  mul := by
    rintro d e x y hx hy
    rcases hx with rfl | hx
    · exact Or.inl (zero_mul _)
    rcases hy with rfl | hy
    · exact Or.inl (mul_zero _)
    right
    have h := totalDegree_mul x y
    omega

namespace Weight
variable {R : Type*} [CommRing R] (w : Weight R) {a : R}

lemma sum {T : Type*} (s : Finset T) {f : T → R} {d : ℤ}
    (hf : ∀ j, w.le d (f j)) : w.le d (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact w.zero _
  | insert j s hj ih => rw [sum_insert hj]; exact w.add (hf j) ih

def extend (ha : w.le 4 a) : Weight (Quad a) where
  le d x := w.le d x.re ∧ w.le (d-2) x.im
  zero d := ⟨w.zero d, w.zero (d-2)⟩
  one := ⟨w.one,w.zero _⟩
  add hx hy := ⟨w.add hx.1 hy.1,w.add hx.2 hy.2⟩
  sub hx hy := ⟨w.sub hx.1 hy.1,w.sub hx.2 hy.2⟩
  mul := by
    intro d e x y hx hy
    constructor
    · rw [QuadraticAlgebra.re_mul]
      apply w.add (w.mul hx.1 hy.1)
      have hb := w.mul (w.mul ha hx.2) hy.2
      rw [show 4 + (d - 2) + (e - 2) = d + e by omega] at hb
      exact hb
    · rw [QuadraticAlgebra.im_mul,zero_mul,zero_mul,add_zero]
      have hl := w.mul hx.1 hy.2
      have hr := w.mul hx.2 hy.1
      rw [show d + (e - 2) = d + e - 2 by omega] at hl
      rw [show d - 2 + e = d + e - 2 by omega] at hr
      exact w.add hl hr

lemma inc_le (ha : w.le 4 a) {d x} (h : w.le d x) :
    (w.extend ha).le d (inc a x) := ⟨h,w.zero _⟩

lemma rad_le (ha : w.le 4 a) : (w.extend ha).le 2 (rad a) :=
  ⟨w.zero _,w.one⟩

/-- Multiplying by the conjugate doubles the allowed weight. -/
lemma norm_le (ha : w.le 4 a) {d : ℤ} {x : Quad a} (hx : (w.extend ha).le d x) :
    w.le (2*d) (QuadraticAlgebra.norm x) := by
  rw [quadNorm,sq,sq]
  have hr := w.mul hx.1 hx.1
  have hi := w.mul ha (w.mul hx.2 hx.2)
  rw [show d + d = 2*d by omega] at hr
  rw [show 4 + (d-2 + (d-2)) = 2*d by omega] at hi
  exact w.sub hr hi

end Weight
end
end RichCircles
