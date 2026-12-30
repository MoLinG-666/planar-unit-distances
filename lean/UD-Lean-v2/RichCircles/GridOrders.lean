module

public import RichCircles.GridTotal

/-! The two reciprocal differences at a place and their product-formula
cancellation. Only the three active field elements have to be included. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts
open Real (log exp)
variable {F V X : Type*} [Field F]

structure Modulus (F : Type*) [Field F] where
  ab : AbsoluteValue F ℝ
  loss : ℝ
  nn : 0 ≤ loss
  triangle : ∀ p q : F, ab p ≤ exp loss * max (ab (p-q)) (ab q)

namespace Modulus
variable (v : Modulus F)

theorem balance {p q : F} (hp : p ≠ 0) (hq : q ≠ 0) (hne : p ≠ q) :
    -log (v.ab (p-q)) + log (v.ab (p⁻¹-q⁻¹)) = -log (v.ab p) + -log (v.ab q) := by
  have ha := (v.ab.pos hp).ne'
  have hb := (v.ab.pos hq).ne'
  have hu := (v.ab.pos (sub_ne_zero.mpr hne)).ne'
  rw [inv_sub_inv hp hq,map_div₀,← neg_sub p q,v.ab.map_neg,v.ab.map_mul,
    Real.log_div hu (mul_ne_zero ha hb),Real.log_mul ha hb]
  ring

def jump {p q : F} (hp : p ≠ 0) (hq : q ≠ 0) (hne : p ≠ q) : Jump where
  a := -log (v.ab p)
  b := -log (v.ab q)
  u := -log (v.ab (p-q))
  d := log (v.ab (p⁻¹-q⁻¹))
  c := v.loss
  balance := v.balance hp hq hne
  nonneg := v.nn
  triangle := by
    apply orderTriangle v.nn
    · simp only [neg_neg,Real.exp_log (v.ab.pos hp),Real.exp_log (v.ab.pos hq),
        Real.exp_log (v.ab.pos (sub_ne_zero.mpr hne))]
      exact v.triangle _ _
    · simp only [neg_neg,Real.exp_log (v.ab.pos hp),Real.exp_log (v.ab.pos hq),
        Real.exp_log (v.ab.pos (sub_ne_zero.mpr hne))]
      have h := v.triangle q p
      rwa [← neg_sub p q,v.ab.map_neg] at h

def ordinary (u : AbsoluteValue F ℝ) : Modulus F where
  ab := u
  loss := log 2
  nn := Real.log_nonneg (by norm_num)
  triangle := by
    intro p q
    rw [Real.exp_log (by norm_num : (0:ℝ) < 2)]
    have h := u.add_le (p-q) q
    rw [sub_add_cancel] at h
    linarith only [h,le_max_left (u (p-q)) (u q),le_max_right (u (p-q)) (u q)]

def ultra (u : AbsoluteValue F ℝ) (h : ∀ p q, u (p+q) ≤ max (u p) (u q)) :
    Modulus F where
  ab := u
  loss := 0
  nn := le_rfl
  triangle := by
    intro p q
    simpa only [Real.exp_zero,one_mul,sub_add_cancel] using h (p-q) q

end Modulus

theorem pathFormula (w : Mass V) (v : V → Modulus F)
    {p q : F} (hp : p ≠ 0) (hq : q ≠ 0) (hne : p ≠ q)
    (pa : w.E (fun i => log ((v i).ab p)) = 0)
    (pb : w.E (fun i => log ((v i).ab q)) = 0)
    (pu : w.E (fun i => log ((v i).ab (p-q))) = 0) :
    w.E (fun i => ((v i).jump hp hq hne).base) = 0 := by
  calc
    _ = w.E (fun i => (1/2)*(log ((v i).ab p) + log ((v i).ab q)) -
        log ((v i).ab (p-q))) := by
      apply w.cong; intro i
      unfold Jump.base Modulus.jump
      dsimp
      ring
    _ = 0 := by rw [Mass.sub,Mass.mul,Mass.add,pa,pb,pu]; norm_num
end RichCircles.Cuts
end
