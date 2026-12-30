module
public import QuantNumBase

@[expose] public section
noncomputable section
namespace RichCircles.Quant
set_option maxHeartbeats 800000

/-! ## A.6. The numerical contradiction between the two estimates on close pairs. -/

lemma markov_scales :
    7.5/7.6 + 2*tau/0.00001 < 1 ∧
    (0.00001:ℝ) + (7.6/10^10)/(1/10^6) < 0.00078 := by norm_num [tau]

lemma radii :
    0.8 + 2*Real.sqrt 2 * 0.06 < 1 ∧
    1/3 + 2*Real.sqrt 2 * 0.035 < 0.44 ∧
    0.38 + 2*Real.sqrt 2 * 0.02 < 0.437 ∧
    1 + 2*Real.sqrt 2 * 0.08 < 1.23 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [sqrt_two_bound]

lemma radius_first {z w : ℝ} (hz : 0 ≤ z)
    (hw : w < 0.44) (h : z ≤ w*(z+1)) : z < 0.8 := by
  nlinarith [mul_lt_mul_of_pos_right hw (show 0 < z+1 by positivity)]

lemma radius_second {z w : ℝ} (hz : 0 ≤ z) (hs : z < 0.437)
    (h : 1 ≤ z*(w+1)) : 1.28 < w := by
  by_contra! hw
  linarith [mul_le_mul_of_nonneg_left hw hz]

lemma log_two_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]

/-- Counting all mesh cells that meet the two disks, before applying
Cauchy–Schwarz. -/
lemma cell_factors :
    (2+2*(0.8:ℝ)/0.06)+(2+2*(1/3)/0.035) ≤ 51 ∧
    (2+2*(0.38:ℝ)/0.02)+(2+2*1/0.08) ≤ 67 := by norm_num

lemma annulus_error :
    51 * Real.sqrt ((1/10^6)/Real.log 2) < 0.062 := by
  rw [← lt_div_iff₀' (by norm_num : (0:ℝ)<51), Real.sqrt_lt' (by norm_num),
    div_lt_iff₀ log_two_pos]
  linarith only [Real.log_two_gt_d9]

lemma pair_error :
    0.00078 + 67 * Real.sqrt ((7.6/10^10)/Real.log 2) < 0.00301 := by
  rw [← lt_sub_iff_add_lt', ← lt_div_iff₀' (by norm_num : (0:ℝ)<67),
    Real.sqrt_lt' (by norm_num), div_lt_iff₀ log_two_pos]
  linarith only [Real.log_two_gt_d9]

/-- Numerical interface to the disk transfers. Here 'small' is the mass
at radius < 1, 'large' the mass at radius > 3, 'annulus' the rest and
'close' the product mass of pairs in the annulus within 0.38.
The geometric transfer and area hypotheses remain explicit. -/
structure DiskComparison where
  small : ℝ
  large : ℝ
  annulus : ℝ
  close : ℝ
  partition : small + large + annulus = 1
  quantile : small ≤ 0.00078
  transfer1 : large ≤ small + 51 * Real.sqrt ((1/10^6)/Real.log 2)
  transfer2 : close ≤ small + 67 * Real.sqrt ((7.6/10^10)/Real.log 2)
  area : (0.19*annulus)^2 ≤ 3.19^2*close

lemma DiskComparison.impossible (d : DiskComparison) : False := by
  have ha : 0.93 < d.annulus := by
    linarith only [d.partition,d.quantile,d.transfer1,annulus_error]
  have hc : d.close < 0.00301 := by
    linarith only [d.quantile,d.transfer2,pair_error]
  have hb : 0.00302 < d.close := by
    linarith only [d.area, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.93) ha.le 2]
  linarith

lemma discrepancy_gap {E : ℝ} (select : E ≤ 7.5 / 10^10 → Nonempty DiskComparison) :
    7.5/10^10 < E := by
  by_contra! h
  obtain ⟨d⟩ := select h
  exact d.impossible

end RichCircles.Quant
end
