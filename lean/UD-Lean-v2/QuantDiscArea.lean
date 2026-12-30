module
public import RichCircles.GridGeometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The lower estimate on close pairs in Appendix A.6 via area of disks. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Disc
open MeasureTheory Cuts Finset
open scoped Classical

private def V := volume.real (Metric.ball (0:ℂ) 1)
private lemma Vpos : 0 < V := ENNReal.toReal_pos
  (Metric.measure_ball_pos volume (0:ℂ) zero_lt_one).ne' measure_ball_lt_top.ne

private def ind (a : ℂ) (r : ℝ) : ℂ → ℝ := (Metric.ball a r).indicator 1
private lemma integ (a : ℂ) (r : ℝ) : Integrable (ind a r) := by
  apply (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
  exact integrableOn_const measure_ball_lt_top.ne

private lemma area (a : ℂ) {r : ℝ} (hr : 0 ≤ r) : ∫ x, ind a r x = r^2 * V := by
  unfold ind V
  rw [integral_indicator_one Metric.isOpen_ball.measurableSet,
    measureReal_def, Measure.addHaar_ball volume a hr,
    Complex.finrank_real_complex, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

private lemma ind_bit (a x : ℂ) (r : ℝ) : ind a r x = bit (dist x a < r) := by
  simp [ind, bit, Set.indicator, Metric.mem_ball]

variable {Q : Type*} (p : Mass Q) (c : Q → ℂ)

private def smear (h : Q → ℝ) (x : ℂ) := p.E fun i => h i * ind (c i) 0.19 x

private lemma smear_int (h : Q → ℝ) : Integrable (smear p c h) :=
  integrable_finsetSum p.set fun i _ => ((integ (c i) 0.19).const_mul (h i)).const_mul (p.w i)

private lemma smear_area (h : Q → ℝ) :
    ∫ x, smear p c h x = p.E h * (0.19^2 * V) := by
  unfold smear Mass.E
  rw [integral_finsetSum _ (fun i _ =>
    ((integ (c i) 0.19).const_mul (h i)).const_mul (p.w i)), sum_mul]
  apply sum_congr rfl
  intro i _
  rw [integral_const_mul, integral_const_mul, area _ (by norm_num), mul_assoc]

def near (h : Q → ℝ) (i : Q) := p.E fun j => h j * bit (dist (c j) (c i) ≤ 0.38)

private lemma overlap (h : Q → ℝ) (hh : ∀ i, 0 ≤ h i) (x : ℂ) :
    smear p c h x ^ 2 ≤ smear p c (fun i => h i * near p c h i) x := by
  rw [sq]
  unfold smear
  rw [←p.right]
  apply p.mono
  intro i
  rw [ind_bit]
  by_cases hi : dist x (c i) < 0.19
  · rw [bit_of hi, mul_one, mul_one]
    apply mul_le_mul_of_nonneg_left _ (hh i)
    apply p.mono
    intro j
    apply mul_le_mul_of_nonneg_left _ (hh j)
    rw [ind_bit]
    by_cases hj : dist x (c j) < 0.19
    · have hk : dist (c j) (c i) ≤ 0.38 := by
        linarith only [dist_triangle_left (c j) (c i) x, hi,hj,dist_comm x (c i),dist_comm x (c j)]
      rw [bit_of hk]
      exact bit_le _
    rw [bit_not hj]
    exact bit_nn _
  simp only [bit_not hi, mul_zero, zero_mul, le_refl]

private lemma outside (h : Q → ℝ) (hs : ∀ i, 3 < ‖c i‖ → h i = 0)
    (x : ℂ) (hx : ¬dist x 0 < 3.19) : smear p c h x = 0 := by
  unfold smear Mass.E
  apply sum_eq_zero
  intro i _
  dsimp only
  rw [ind_bit]
  by_cases hi : 3 < ‖c i‖
  · rw [hs i hi, zero_mul, mul_zero]
  have hh : ¬dist x (c i) < 0.19 := by
    linarith only [hx, hi, dist_triangle x (c i) 0, dist_zero_right (c i)]
  rw [bit_not hh, mul_zero, mul_zero]

/-- Weighted close-pair inequality in the radius three disk. The mass
need not be uniform and can have repeated locations. -/
theorem close_area (h : Q → ℝ) (hh : ∀ i, 0 ≤ h i)
    (hs : ∀ i, 3 < ‖c i‖ → h i = 0) :
    (0.19 * p.E h)^2 ≤ 3.19^2 * p.E (fun i => h i * near p c h i) := by
  let g := fun i => h i * near p c h i
  let t := 0.19^2 * p.E h
  have point (x : ℂ) :
      2*3.19^2*t * smear p c h x ≤
      (3.19^2)^2 * smear p c g x + t^2 * ind 0 3.19 x := by
    have ho : smear p c h x ^ 2 ≤ smear p c g x := overlap p c h hh x
    rw [ind_bit]
    by_cases hx : dist x 0 < 3.19
    · rw [bit_of hx]
      linarith only [ho, sq_nonneg (3.19^2 * smear p c h x - t)]
    rw [bit_not hx, outside p c h hs x hx] at *
    linarith only [ho]
  have iv := integral_mono ((smear_int p c h).const_mul (2*3.19^2*t))
    (((smear_int p c g).const_mul ((3.19^2)^2)).add ((integ 0 3.19).const_mul (t^2))) point
  simp only [Pi.add_apply] at iv
  rw [integral_const_mul, integral_add ((smear_int p c g).const_mul _)
    ((integ 0 3.19).const_mul _), integral_const_mul, integral_const_mul,
    smear_area, smear_area, area _ (by norm_num)] at iv
  apply le_of_mul_le_mul_right _ Vpos
  unfold t g at iv
  linarith only [iv]

end RichCircles.Quant.Disc
end
