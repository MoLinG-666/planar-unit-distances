module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! Elementary real expectations used in the four-edge walk proof. -/
@[expose] public section
noncomputable section
namespace RichCircles.Walk
open Finset
variable {X Y Z : Type*}

/-- A positive normalized expectation. All applications are finite sums. -/
structure Law (X : Type*) where
  E : (X → ℝ) → ℝ
  const : ∀ c, E (fun _ => c) = c
  add : ∀ f g, E (fun x => f x + g x) = E f + E g
  scale : ∀ c f, E (fun x => c * f x) = c * E f
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → E f ≤ E g

namespace Law
variable (p : Law X)

theorem congr {f g : X → ℝ} (he : ∀ x, f x = g x) : p.E f = p.E g :=
  congrArg p.E (funext he)

theorem right (f : X → ℝ) (c : ℝ) : p.E (fun x => f x * c) = p.E f * c := by
  simpa only [mul_comm c] using p.scale c f

theorem sub (f g : X → ℝ) : p.E (fun x => f x - g x) = p.E f - p.E g := by
  simpa only [neg_one_mul, sub_eq_add_neg, p.scale] using
    (p.add f (fun x => (-1) * g x)).trans (congrArg (p.E f + ·) (p.scale (-1) g))

theorem nonneg {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ p.E f := by
  simpa only [p.const] using p.mono (f := fun _ => 0) hf

theorem le {f : X → ℝ} {c : ℝ} (hf : ∀ x, f x ≤ c) : p.E f ≤ c := by
  simpa only [p.const] using p.mono (g := fun _ => c) hf

theorem absBound {f : X → ℝ} (hf : ∀ x, |f x| ≤ 1) : |p.E f| ≤ 1 := by
  rw [abs_le]
  refine ⟨?_,p.le fun x => (abs_le.mp (hf x)).2⟩
  simpa only [p.const] using p.mono (f := fun _ => -1) (g := f)
    (fun x => (abs_le.mp (hf x)).1)

theorem sum (s : Finset Y) (f : Y → X → ℝ) :
    p.E (fun x => ∑ y ∈ s, f y x) = ∑ y ∈ s, p.E (f y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [p.const]
  | insert y s h ih => simp only [sum_insert h, p.add, ih]

def weighted [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (mass : ∑ x, w x = 1) : Law X where
  E f := ∑ x, w x * f x
  const c := by rw [← sum_mul, mass, one_mul]
  add f g := by simp only [mul_add,sum_add_distrib]
  scale c f := by rw [mul_sum]; exact sum_congr rfl (fun x _ => by ring)
  mono h := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hw x)

def mix (k : X → Law Y) : Law Y where
  E f := p.E fun x => (k x).E f
  const c := by simp only [Law.const]
  add f g := by simp only [Law.add]
  scale c f := by simp only [Law.scale]
  mono h := p.mono fun x => (k x).mono h

def prod (q : Law Y) : Law (X × Y) where
  E f := p.E fun x => q.E fun y => f (x,y)
  const c := by simp only [Law.const]
  add f g := by simp only [Law.add]
  scale c f := by simp only [Law.scale]
  mono h := p.mono fun x => q.mono fun y => h (x,y)

theorem prodEval (q : Law Y) (f : X × Y → ℝ) :
    (p.prod q).E f = p.E (fun x => q.E fun y => f (x,y)) := rfl

theorem prodSplit (q : Law Y) (f : X → ℝ) (g : Y → ℝ) :
    (p.prod q).E (fun z => f z.1 * g z.2) = p.E f * q.E g := by
  simp only [prodEval, Law.scale, Law.right]

/-- Cauchy-Schwarz with a bounded first factor, by completing a square. -/
theorem cs (f g : X → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    (p.E (fun x => f x * g x))^2 ≤ p.E (fun x => (g x)^2) := by
  let a := p.E fun x => f x * g x
  have h : p.E (fun x => 2*a * (f x * g x)) ≤ p.E (fun x => (g x)^2 + a^2) := by
    apply p.mono
    intro x
    have ht : (f x)^2 ≤ 1 := by
      nlinarith [abs_le.mp (hf x)]
    nlinarith only [sq_nonneg (g x - a*f x),mul_le_mul_of_nonneg_left ht (sq_nonneg a)]
  rw [p.scale,p.add,p.const] at h
  change 2*a*a ≤ _ + a^2 at h
  change a^2 ≤ _
  linarith

/-- The tangent inequality for log, averaged at a prescribed positive upper bound. -/
theorem logUpper {f : X → ℝ} {b : ℝ} (hf : ∀ x, 0 < f x) (hb : 0 < b)
    (h : p.E f ≤ b) : p.E (fun x => Real.log (f x)) ≤ Real.log b := by
  have pt : p.E (fun x => Real.log (f x) - Real.log b) ≤
      p.E (fun x => f x * b⁻¹ - 1) := by
    apply p.mono
    intro x
    rw [← Real.log_div (hf x).ne' hb.ne', ← div_eq_mul_inv]
    exact Real.log_le_sub_one_of_pos (div_pos (hf x) hb)
  rw [p.sub,p.const,p.sub,p.right,p.const,← div_eq_mul_inv] at pt
  linarith [(div_le_one hb).mpr h]

end Law
end RichCircles.Walk
end
