module

public import RichCircles.GridSwitch

/-! Finite positive weighted sums. Place weights need not add to one.
The path measure may be restricted to distinct endpoints. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts
open Finset
open scoped Classical
variable {X Y : Type*}

structure Mass (X : Type*) where
  set : Finset X
  w : X → ℝ
  pos : ∀ i, 0 ≤ w i

namespace Mass
variable (p : Mass X)
def E (f : X → ℝ) := ∑ x ∈ p.set, p.w x * f x
def total := p.E (fun _ => 1)
lemma mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : p.E f ≤ p.E g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.pos x)
lemma cong {f g : X → ℝ} (h : ∀ x, f x = g x) : p.E f = p.E g := congrArg p.E (funext h)
lemma nn {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ p.E f :=
  sum_nonneg fun x _ => mul_nonneg (p.pos x) (h x)
lemma add (f g : X → ℝ) : p.E (fun i => f i + g i) = p.E f + p.E g := by
  simp only [E,mul_add,sum_add_distrib]
lemma sub (f g : X → ℝ) : p.E (fun i => f i - g i) = p.E f - p.E g := by
  simp only [E,mul_sub,sum_sub_distrib]
lemma mul (a : ℝ) (f : X → ℝ) : p.E (fun i => a * f i) = a * p.E f := by
  rw [E,E,mul_sum]
  exact sum_congr rfl fun _ _ => by ring
lemma right (f : X → ℝ) (a : ℝ) : p.E (fun i => f i * a) = p.E f * a := by
  simp only [E,← mul_assoc,← sum_mul]
lemma const (a : ℝ) : p.E (fun _ => a) = a*p.total := by
  simpa only [mul_one,total] using p.mul a (fun _ => 1)
lemma swap (q : Mass Y) (f : X → Y → ℝ) :
    p.E (fun x => q.E (f x)) = q.E (fun y => p.E (fun x => f x y)) := by
  simp only [E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
lemma cs (f : X → ℝ) : p.E f ^ 2 ≤ p.total * p.E (fun i => f i ^ 2) := by
  unfold total E
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun x _ => mul_nonneg (p.pos x) zero_le_one
  · exact fun x _ => mul_nonneg (p.pos x) (sq_nonneg _)
  · intro x _; exact le_of_eq (by ring)
lemma product (f g h : X → ℝ) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (hf : ∀ x, f x ^ 2 ≤ g x * h x) : p.E f ^ 2 ≤ p.E g * p.E h := by
  unfold E
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun x _ => mul_nonneg (p.pos x) (hg x)
  · exact fun x _ => mul_nonneg (p.pos x) (hh x)
  · intro x _
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (hf x) (sq_nonneg _)).trans (le_of_eq (by ring))
end Mass

def bit (p : Prop) : ℝ := if p then 1 else 0
lemma bit_nn (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> norm_num
lemma bit_le (p : Prop) : bit p ≤ 1 := by unfold bit; split <;> norm_num
lemma bit_of {p : Prop} (h : p) : bit p = 1 := by simp [bit,h]
lemma bit_not {p : Prop} (h : ¬p) : bit p = 0 := by simp [bit,h]

end RichCircles.Cuts
end
