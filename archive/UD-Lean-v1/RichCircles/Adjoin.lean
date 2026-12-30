module

public import RichCircles.Branch
public import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! Adjoining one square root. All computations take place in rings.
The norm detects zero, and the remaining square classes stay independent. -/
@[expose] public section
namespace RichCircles
noncomputable section

variable {R : Type*} [CommRing R] {a : R}
abbrev Quad (a : R) := QuadraticAlgebra R a 0
abbrev inc (a : R) := algebraMap R (Quad a)
abbrev rad (a : R) : Quad a := QuadraticAlgebra.omega

lemma quadNorm (x : Quad a) :
    QuadraticAlgebra.norm x = x.re ^ 2 - a * x.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

/-- Either square root in ℂ extends a specialization of the old ring.
Both extensions are valid even when the value of a is zero. -/
def extendAt (f : R →+* ℂ) (s : ℂ) (hs : s ^ 2 = f a) : Quad a →+* ℂ where
  toFun x := f x.re + f x.im * s
  map_zero' := by simp
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' x y := by simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,map_add]; ring
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,map_add,map_mul,map_zero]
    rw [← hs]
    ring

lemma extendInc (f : R →+* ℂ) (s : ℂ) (hs : s ^ 2 = f a) (r : R) :
    extendAt f s hs (inc a r) = f r := by
  change f r + f 0 * s = _
  simp

lemma extendRad (f : R →+* ℂ) (s : ℂ) (hs : s ^ 2 = f a) :
    extendAt f s hs (rad a) = s := by
  change f 0 + f 1 * s = _
  simp

lemma vanishNorm (f : R →+* ℂ) (s : ℂ) (hs : s ^ 2 = f a) (x : Quad a)
    (hx : extendAt f s hs x = 0) : f (QuadraticAlgebra.norm x) = 0 := by
  rw [← extendInc f s hs, inc, QuadraticAlgebra.algebraMap_norm_eq_mul_star,
    map_mul,hx,zero_mul]

variable [NoZeroDivisors R]

lemma normDetect (ha : NonSquare a) {x : Quad a} (h : QuadraticAlgebra.norm x = 0) : x = 0 := by
  rw [quadNorm,sub_eq_zero] at h
  have hi := ha _ _ h
  have hr : x.re = 0 := by simpa [hi] using h
  exact QuadraticAlgebra.ext hr hi

lemma quadDomain (ha : NonSquare a) : NoZeroDivisors (Quad a) := by
  constructor
  intro x y hxy
  have h := congrArg QuadraticAlgebra.norm hxy
  rw [map_mul,QuadraticAlgebra.norm_zero] at h
  exact (mul_eq_zero.mp h).imp (normDetect ha) (normDetect ha)

variable [CharZero R]

/-- If P and aP were nonsquare before adjoining √a, then P remains
nonsquare afterwards. Clearing the denominator uses its conjugate. -/
theorem keepNonSquare {p : R} (ha : NonSquare a) (hp : NonSquare p)
    (hap : NonSquare (a*p)) : NonSquare (inc a p) := by
  intro x y hxy
  let z := x * star y
  have hz : z ^ 2 = inc a (p * (QuadraticAlgebra.norm y)^2) := by
    rw [map_mul,map_pow]
    unfold z
    rw [mul_pow,hxy]
    rw [show inc a (QuadraticAlgebra.norm y) = y * star y from
      QuadraticAlgebra.algebraMap_norm_eq_mul_star y]
    ring
  have hr := congrArg QuadraticAlgebra.re hz
  have hi := congrArg QuadraticAlgebra.im hz
  simp only [sq, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, inc,
    QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im] at hr hi
  have hz' : (2 : R) * (z.re * z.im) = 0 := by
    calc
      _ = z.re * z.im + z.im * z.re + 0 * z.im * z.im := by ring
      _ = 0 := hi
  have prod := (mul_eq_zero.mp hz').resolve_left (by norm_num)
  apply normDetect ha
  rcases mul_eq_zero.mp prod with h | h
  · apply hap (a * z.im)
    rw [h] at hr
    calc
      _ = a * (0 * 0 + a * z.im * z.im) := by ring
      _ = _ := by rw [hr]; ring
  · apply hp z.re
    simpa [h, sq] using hr

end
end RichCircles
