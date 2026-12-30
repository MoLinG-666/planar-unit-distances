module
public import SquarePaths

/-! Realization on a reciprocal path at a complex place. In addition to
the probability calculation, a deterministic implication holds for every
realization of the two grids, including all boundary placements. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Squares
open MeasureTheory Set Real GridPatterns
open scoped Classical
variable {V : Type*}

def complexAbs : AbsoluteValue ℂ ℝ where
  toFun := fun x => ‖x‖
  map_mul' := norm_mul
  nonneg' := norm_nonneg
  eq_zero' := fun _ => norm_eq_zero
  add_le' := norm_add_le

/-- Only the two reciprocal edge equations and distinct first coordinates
are needed to construct a path with the correct orders. -/
theorem reciprocal (z w : V → ℂ) (x q y : V) (hx : z x ≠ z q) (hy : z y ≠ z q)
    (hxy : z x ≠ z y) (ex : w x - w q = (z x-z q)⁻¹) (ey : w y - w q = (z y-z q)⁻¹) :
    ∃ j : Jump, j.c = log 2 ∧ Distances z w x q y j := by
  let p := z x - z q
  let r := z y - z q
  have hp : p ≠ 0 := sub_ne_zero.mpr hx
  have hr : r ≠ 0 := sub_ne_zero.mpr hy
  have hn : p ≠ r := by unfold p r; exact fun h => hxy (sub_left_injective h)
  let v := Modulus.ordinary complexAbs
  refine ⟨v.jump hp hr hn,rfl,?_⟩
  have h1 : w x - w y = p⁻¹ - r⁻¹ := by
    unfold p r; rw [← ex,← ey]; ring
  have h2 : z x - z y = p-r := by unfold p r; ring
  have h3 : p⁻¹ ≠ r⁻¹ := fun e => hn (inv_injective e)
  have pos {c : ℂ} (hc : c ≠ 0) : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have inv (c : ℂ) (h : c ≠ 0) : ‖c⁻¹‖ = exp (-log ‖c‖) := by
    rw [norm_inv,exp_neg,exp_log (pos h)]
  constructor
  · change ‖p‖ = exp (- -log ‖p‖); rw [neg_neg,exp_log (pos hp)]
  · change ‖r‖ = exp (- -log ‖r‖); rw [neg_neg,exp_log (pos hr)]
  · change ‖z x-z y‖ = exp (- -log ‖p-r‖); rw [h2,neg_neg,exp_log (pos (sub_ne_zero.mpr hn))]
  · rw [ex]; exact inv p hp
  · rw [ey]; exact inv r hr
  · change ‖w x-w y‖ = exp (log ‖p⁻¹-r⁻¹‖)
    rw [h1,exp_log (pos (sub_ne_zero.mpr h3))]

lemma sameFloor {a b : ℝ} (h : ⌊a⌋ = ⌊b⌋) : |a-b| < 1 := by
  have ha := Int.floor_le a
  have ha' := Int.lt_floor_add_one a
  rw [h] at ha ha'
  rw [abs_lt]; constructor <;> linarith only [ha,ha',Int.floor_le b,Int.lt_floor_add_one b]

lemma scaledNorm (s θ : ℝ) : ‖scale s θ‖ = exp s / 4 := by
  rw [scale,norm_mul,Complex.norm_real,Real.norm_eq_abs, abs_of_pos (by positivity),
    Complex.norm_exp_ofReal_mul_I,mul_one]

theorem diameter {z : V → ℂ} {s : ℝ} {x y : V} {ω : Frame} (h : hits z s x y ω) :
    exp s * ‖z x - z y‖ < 4 * √2 := by
  let m := scale s ω.1
  let p := m*z x + offset ω.2
  let r := m*z y + offset ω.2
  have hh : (⌊p.re⌋,⌊p.im⌋) = (⌊r.re⌋,⌊r.im⌋) := h
  have h1 := sameFloor (Prod.mk.inj hh).1
  have h2 := sameFloor (Prod.mk.inj hh).2
  have bound {a : ℝ} (ha : |a| < 1) : a*a < 1 := by
    have e := pow_lt_pow_left₀ ha (abs_nonneg a) (by decide : (2:ℕ) ≠ 0)
    rw [sq_abs,one_pow,sq] at e
    exact e
  have e : ‖p-r‖ < √2 := by
    have hn : ‖p-r‖^2 < 2 := by
      rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
      linarith only [bound h1,bound h2]
    nlinarith only [hn,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  rw [show p-r = scale s ω.1 * (z x-z y) by unfold p r m; ring,norm_mul,scaledNorm] at e
  linarith only [e]

theorem doubleWindow {z w : V → ℂ} {s u d : ℝ} {x y : V}
    (hz : ‖z x-z y‖ = exp (-u)) (hw : ‖w x-w y‖ = exp d) (ω ν : Frame)
    (hr : hits z s x y ω) (hc : hits w (-s) x y ν) :
    d-cutoff < s ∧ s < u+cutoff := by
  have a := diameter hr
  have b := diameter hc
  rw [hz,← exp_add,← lt_log_iff_exp_lt (by positivity)] at a
  rw [hw,← exp_add,← lt_log_iff_exp_lt (by positivity)] at b
  unfold cutoff; constructor <;> linarith only [a,b]

theorem Distances.doubleBound {z w : V → ℂ} {x q y : V} {j : Jump}
    (D : Distances z w x q y j) (s : ℝ) (ω ν : Frame) :
    bit (hits z s x y ω ∧ hits w (-s) x y ν) ≤ j.possible cutoff s := by
  by_cases h : hits z s x y ω ∧ hits w (-s) x y ν
  · obtain ⟨a,b⟩ := doubleWindow D.zu D.wd ω ν h.1 h.2
    unfold Jump.possible
    rw [bit_of (And.intro a.le b.le)]
    exact bit_le _
  · rw [bit_not h]; exact bit_nn _

end RichCircles.Cuts.Squares
end
