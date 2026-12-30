module
public import EndLabels

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic.Finish
open MeasureTheory Walk Finset Filter GridPatterns Topology
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {p : Params}

namespace ExpansionData
lemma calcRare {j d u f : ℝ} (hf : 0 ≤ f) (hp : 0 < p.τ) (hu : 0 ≤ u)
    (w : j ≤ d) (t : d ≤ p.H*(f+u)) (g : d ≤ 2*p.H*p.τ → j ≤ p.η*d) :
    j ≤ 2*p.H*p.η*f + 2*p.H/p.τ*f^2 + 2*p.H*u := by
  have H : 0 ≤ p.H := by linarith only [p.hH]
  have x : 0 ≤ 2*p.H*p.η*f := by have := p.he; positivity
  have y : 0 ≤ 2*p.H/p.τ*f^2 := by positivity
  rcases le_total f u with l|l
  · linarith only [x,y,w,t,mul_le_mul_of_nonneg_left l H]
  have r : d ≤ 2*p.H*f := by linarith only [t,mul_le_mul_of_nonneg_left l H]
  rcases le_total f p.τ with a|a
  · have z := g (r.trans (mul_le_mul_of_nonneg_left a (by positivity)))
    linarith only [z,y,mul_le_mul_of_nonneg_left r p.he,mul_nonneg H hu]
  · have j' : 2*p.H*f ≤ 2*p.H/p.τ*f^2 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ 2*p.H*f by positivity)]
    linarith only [w,r,x,j',mul_nonneg H hu]

variable (e : Expansion G p)

lemma rare (i : Labels P Q) (d : P × Q → ℝ) (f : ℝ) (h : G.inc.E d = f)
    (hf : 0 ≤ f) (hp : 0 < p.τ) :
    G.inc.E (fun x => joint e x i) ≤
    2*p.H*p.η*f + 2*p.H/p.τ*f^2 + 2*p.H*G.inc.E (fun x => |gapB x i - d x|) := by
  let u := G.inc.E (fun x => |gapB x i - d x|)
  have hu : 0 ≤ u := G.inc.nonneg fun _ => abs_nonneg _
  have k := G.inc.mono (f := fun x => gapB x i) (g := fun x => d x + |gapB x i-d x|)
    (fun x => by linarith only [le_abs_self (gapB x i-d x)])
  rw [Law.add,h] at k
  have H : 0 ≤ p.H := by linarith only [p.hH]
  have t := (control e i).trans (mul_le_mul_of_nonneg_left k H)
  let U := fun x => i (.inl x) ≠ key e i
  let V := fun q => i (.inr q) ≠ key e i
  exact calcRare hf hp hu (Edge.rect_le G U V) t (e.small U V)
end ExpansionData
end RichCircles.Cuts.Arithmetic.Finish
end
