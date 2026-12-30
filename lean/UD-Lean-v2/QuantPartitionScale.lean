module
public import QuantPartitionLog
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! The size of a retained piece and the numerical constants arising from the sweep. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant

theorem floor_budget {n d : ℝ} (hd : 1 ≤ d) (hn : d^2 ≤ n) :
    0 < ⌊n/d^2⌋₊ ∧ n / (⌊n/d^2⌋₊ : ℝ) ≤ 2*d^2 := by
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have d2 : 0 < d^2 := by positivity
  have ho : 1 ≤ n/d^2 := (one_le_div d2).mpr hn
  have ho' : 1 ≤ ⌊n/d^2⌋₊ := Nat.floor_pos.mpr ho
  have ho'' : 1 ≤ (⌊n/d^2⌋₊ : ℝ) := by exact_mod_cast ho'
  refine ⟨ho', ?_⟩
  have hle : n/d^2 ≤ 2*(⌊n/d^2⌋₊ : ℝ) :=
    le_trans (Nat.lt_floor_add_one _).le (by linarith)
  apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one ho'')).mpr
  linarith only [(div_le_iff₀ d2).mp hle]

theorem cutting_budget {n d k c r L b x : ℝ} (hd : 1 ≤ d) (hn : 0 ≤ n)
    (hk : 1 ≤ k) (hc : 0 ≤ c) (hr : 0 < r) (hL : 0 ≤ L)
    (hb : n / b ≤ 2*d^2) (hx : 0 ≤ x) (hxi : x ≤ n/d * k + c*(n/d^2)^2/r) :
    (d*L+1)*(n+2*n)+(43*(1+(d*L+1)^2)+n/b)*x ≤
      (L+1)^2 * (300*k*n*d + 300*c*n^2/(d^2*r)) := by
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hL1 : 1 ≤ L+1 := by linarith
  have hL2 : 1 ≤ (L+1)^2 := one_le_pow₀ hL1
  have hD2 : 1 ≤ d^2 := one_le_pow₀ hd
  have hle : d*L+1 ≤ d*(L+1) := by linarith
  have hsq : (d*L+1)^2 ≤ (L+1)^2*d^2 := by
    rw [←mul_pow, mul_comm (L+1)]
    exact pow_le_pow_left₀ (by positivity) hle 2
  have hcst : d^2 ≤ (L+1)^2*d^2 := le_mul_of_one_le_left (by positivity) hL2
  have hmul : 43*(1+(d*L+1)^2)+n/b ≤ 88*(L+1)^2*d^2 := by
    linarith only [hD2,hcst,hsq,hb]
  have hterms : (d*L+1)*(n+2*n) ≤ (L+1)^2 * (3*k*n*d) := by
    have hLsq : L+1 ≤ (L+1)^2 := by nlinarith [sq_nonneg L]
    have hkk : (L+1)^2 ≤ (L+1)^2*k := le_mul_of_one_le_right (by positivity) hk
    have hh : d*L+1 ≤ d*((L+1)^2*k) :=
      hle.trans (mul_le_mul_of_nonneg_left (hLsq.trans hkk) hd0.le)
    linarith only [mul_le_mul_of_nonneg_right hh hn]
  calc
    _ ≤ (L+1)^2 * (3*k*n*d) + 88*(L+1)^2*d^2 * (n/d * k + c*(n/d^2)^2/r) :=
       add_le_add hterms (mul_le_mul hmul hxi hx (by positivity))
    _ = (L+1)^2 * (91*k*n*d + 88*c*n^2/(d^2*r)) := by field_simp; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add
      · linarith only [show 0 ≤ k*n*d by positivity]
      · apply div_le_div_of_nonneg_right _ (by positivity)
        linarith only [show 0 ≤ c*n^2 by positivity]

end RichCircles.Quant
end
