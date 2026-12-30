module
public import QuantDiscArea
public import QuantDiscGrid

/-! The two reciprocal equations force a discrepancy in a group at one point.
The coordinates are translated so that the point is the origin. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Disc
open Cuts
open scoped Classical

/-- Indices can have zero weight. Coordinates at unused indices may be
completed by repeating an incident edge. -/
structure GroupData (Q X : Type*) where
  ν : Mass Q
  p : Q → Mass X
  unit : ν.total = 1
  norm : ∀ i, (p i).total = 1
  c : Q → ℂ
  b : Q → ℂ
  z : Q → X → ℂ
  w : Q → X → ℂ
  prod : ∀ i, c i * b i = 1
  edge : ∀ i j, (z i j - c i)*(w i j - b i) = 1

namespace GroupData
variable {Q X : Type*} (G : GroupData Q X)

def small := prob G.ν (fun i => ‖G.c i‖ < 1)
def large := prob G.ν (fun i => 3 < ‖G.c i‖)
def A (i : Q) := bit (1 ≤ ‖G.c i‖ ∧ ‖G.c i‖ ≤ 3)
def annulus := G.ν.E G.A
def close := G.ν.E fun i => G.A i * near G.ν G.c G.A i

lemma partition : G.small + G.large + G.annulus = 1 := by
  unfold small large annulus prob
  rw [←G.ν.add,←G.ν.add]
  refine Eq.trans ?_ G.unit
  apply G.ν.cong
  intro i
  rcases lt_or_ge ‖G.c i‖ 1 with h|h
  · have h' : ‖G.c i‖ ≤ 3 := by linarith
    simp [A,bit,h,not_le.mpr h,not_lt.mpr h']
  rcases lt_or_ge 3 ‖G.c i‖ with h'|h'
  · simp [A,bit,h,not_lt.mpr h,h',not_le.mpr h']
  simp [A,bit,h,not_lt.mpr h,h',not_lt.mpr h']

lemma area_le : (0.19 * G.annulus)^2 ≤ 3.19^2 * G.close := by
  apply close_area _ _ _ (fun _ => bit_nn _)
  exact fun i hi => bit_not (fun h => not_le.mpr hi h.2)

lemma prod_norm (i : Q) : ‖G.c i‖ * ‖G.b i‖ = 1 := by
  rw [← norm_mul, G.prod, norm_one]

lemma at_unit {i : Q} (hi : ‖G.c i‖ = 1) (j : X) (h : ‖G.w i j‖ < 0.44) :
    ‖G.z i j‖ < 0.8 := by
  have hEq : G.z i j = G.w i j * G.c i * (G.z i j - G.c i) := by
    linear_combination -(G.c i) * G.edge i j + (G.c i - G.z i j) * G.prod i
  have hh := congrArg (fun z : ℂ => ‖z‖) hEq
  rw [norm_mul, norm_mul, hi, mul_one] at hh
  apply radius_first (norm_nonneg _) h
  have htri := norm_sub_le (G.z i j) (G.c i)
  rw [hi] at htri
  exact hh.le.trans (mul_le_mul_of_nonneg_left htri (norm_nonneg _))

lemma too_close {i : Q} (hi : 1 ≤ ‖G.c i‖) (j : X) (h : dist (G.z i j) (G.c i) < 0.437) :
    1.28 < ‖G.w i j‖ := by
  have hb : ‖G.b i‖ ≤ 1 := (le_mul_of_one_le_left (norm_nonneg _) hi).trans_eq (G.prod_norm i)
  rw [dist_eq_norm] at h
  apply radius_second (norm_nonneg _) h
  have hEq := congrArg (fun z : ℂ => ‖z‖) (G.edge i j)
  rw [norm_mul, norm_one] at hEq
  exact hEq.ge.trans (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add_right hb _)) (norm_nonneg _))

def cost (e : ℝ) := Real.sqrt (e/Real.log 2)

/-- The first two grid bands force most mass into the annulus. -/
lemma transfer1 {i : Q} {e : ℝ} (hi : ‖G.c i‖ = 1) (he : e ≤ 1/10^6)
    (hz : band G.ν (G.p i) G.c (G.z i) e 0.06)
    (hw : band G.ν (G.p i) G.b (G.w i) e 0.035) :
    G.large ≤ G.small + 51 * cost (1/10^6) := by
  have a := transfer_disk 0 (by norm_num) (by norm_num) radii.1 hz.flip
  have b := transfer_disk 0 (by norm_num) (by norm_num) radii.2.1 hw
  simp only [dist_zero_right] at a b
  have h1 : G.large ≤ prob G.ν (fun i => ‖G.b i‖ ≤ 1/3) := by
    apply prob_mono
    intro j hj
    linarith only [mul_le_mul_of_nonneg_right hj.le (norm_nonneg (G.b j)), G.prod_norm j]
  have h2 : prob (G.p i) (fun j => ‖G.w i j‖ < 0.44) ≤ prob (G.p i) (fun j => ‖G.z i j‖ ≤ 0.8) :=
    prob_mono _ fun j hj => (G.at_unit hi j hj).le
  have hcost := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right he log_two_pos.le)
  unfold small cost
  linarith only [a,b,h1,h2,hcost,
    mul_le_mul_of_nonneg_right cell_factors.1 (Real.sqrt_nonneg (e / Real.log 2))]

lemma close_one (i : Q) {e : ℝ}
    (hz : band G.ν (G.p i) G.c (G.z i) e 0.02)
    (hw : band G.ν (G.p i) G.b (G.w i) e 0.08) :
    G.A i * near G.ν G.c G.A i ≤ G.small + 67 * cost e := by
  by_cases hi : 1 ≤ ‖G.c i‖ ∧ ‖G.c i‖ ≤ 3
  · rw [A, bit_of hi, one_mul]
    have a := transfer_disk (G.c i) (by norm_num) (by norm_num) radii.2.2.1 hz
    have b := transfer_disk 0 (by norm_num) (by norm_num) radii.2.2.2 hw
    simp only [dist_zero_right] at b
    have h1 : prob G.ν (fun j => ¬ ‖G.c j‖ < 1) ≤ prob G.ν (fun j => ‖G.b j‖ ≤ 1) := by
      apply prob_mono
      exact fun j hj => (le_mul_of_one_le_left (norm_nonneg _) (not_lt.mp hj)).trans_eq (G.prod_norm j)
    have h2 : near G.ν G.c G.A i ≤ prob G.ν (fun j => dist (G.c j) (G.c i) ≤ 0.38) :=
      G.ν.mono fun j => mul_le_of_le_one_left (bit_nn _) (bit_le _)
    have h3 := prob_disjoint (G.p i) (G.norm i)
      (A := fun j => dist (G.z i j) (G.c i) < 0.437) (B := fun j => ‖G.w i j‖ < 1.23)
      fun j hj hk => by linarith only [G.too_close hi.1 j hj,hk]
    unfold small cost
    linarith only [a,b,h1,h2,h3,prob_add_neg G.ν G.unit (fun i => ‖G.c i‖ < 1),
      mul_le_mul_of_nonneg_right cell_factors.2 (Real.sqrt_nonneg (e / Real.log 2))]
  rw [A, bit_not hi, zero_mul]
  exact add_nonneg (prob_nn _ _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

lemma transfer2 {e : Q → ℝ} (he : ∀ i, 0 ≤ e i) (hm : G.ν.E e ≤ 7.6/10^10)
    (hz : ∀ i, band G.ν (G.p i) G.c (G.z i) (e i) 0.02)
    (hw : ∀ i, band G.ν (G.p i) G.b (G.w i) (e i) 0.08) :
    G.close ≤ G.small + 67 * cost (7.6/10^10) := by
  have h := G.ν.mono fun i => G.close_one i (hz i) (hw i)
  rw [G.ν.add,G.ν.const,G.unit,mul_one,G.ν.mul] at h
  have m : G.ν.E (fun i => cost (e i)) ≤ cost (7.6/10^10) := by
    apply Real.le_sqrt_of_sq_le
    have cs := G.ν.cs (fun i => cost (e i))
    rw [G.unit,one_mul] at cs
    refine cs.trans ?_
    have e1 : ∀ i, cost (e i)^2 = (Real.log 2)⁻¹ * e i := fun i => by
      rw [cost, Real.sq_sqrt (div_nonneg (he i) log_two_pos.le), div_eq_inv_mul]
    simp_rw [e1, G.ν.mul, ←div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hm log_two_pos.le
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left m (by norm_num)) _)

/-- One group cannot have small mean discrepancy when the four indicated
bands are available at a normalized centre of low quantile. -/
theorem obstruction {e : Q → ℝ} (he : ∀ i, 0 ≤ e i) {i : Q} (hi : ‖G.c i‖ = 1)
    (hq : G.small ≤ 0.00078) (he0 : e i ≤ 1/10^6)
    (hz0 : band G.ν (G.p i) G.c (G.z i) (e i) 0.06)
    (hw0 : band G.ν (G.p i) G.b (G.w i) (e i) 0.035)
    (hz : ∀ j, band G.ν (G.p j) G.c (G.z j) (e j) 0.02)
    (hw : ∀ j, band G.ν (G.p j) G.b (G.w j) (e j) 0.08) :
    7.6/10^10 < G.ν.E e := by
  by_contra! hm
  exact DiskComparison.impossible ⟨G.small,G.large,G.annulus,G.close,G.partition,hq,
    G.transfer1 hi he0 hz0 hw0,G.transfer2 he hm hz hw,G.area_le⟩

end GroupData
end RichCircles.Quant.Disc
end
