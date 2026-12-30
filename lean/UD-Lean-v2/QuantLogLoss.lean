module
public import QuantPartitionLog
public import QuantBalance

/-! Absorb the sweep loss with the extra room in Section 12.
This argument never rounds a tiny power saving to a floating point value. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant

set_option maxHeartbeats 400000 in
theorem logarithmic_loss (e : ℝ) (he : 0 < e) :
    ∃ A : ℝ, 0 < A ∧ ∀ m : ℕ, 1 ≤ (m:ℝ) → planeLog m ^ 2 ≤ A * (m:ℝ)^e := by
  let C : ℝ := 51850^(e/12) / (e/12) + 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C^2, by positivity, fun m hm => ?_⟩
  let n := (m : ℝ)
  have hn : 1 ≤ n := hm
  have pn : 0 < n := by linarith
  have h1 : 1 ≤ n^6 := one_le_pow₀ hn
  have hl : 10*(81*(1+n)^6+1) ≤ 51850*n^6 := by
    have ha := pow_le_pow_left₀ (by positivity : 0 ≤ 1+n) (show 1+n ≤ 2*n by linarith) 6
    linarith only [ha,h1]
  have ep : 0 < e/12 := by positivity
  have h2 : planeLog m ≤ C*n^(e/2) := calc
    _ ≤ (10*(81*(1+n)^6+1))^(e/12)/(e/12)+1 :=
      add_le_add_left (Real.log_le_rpow_div (by positivity) ep) _
    _ ≤ (51850*n^6)^(e/12)/(e/12)+1 := by gcongr
    _ = 51850^(e/12)/(e/12) * n^(e/2)+1 := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul pn.le,
        show (↑(6:ℕ) : ℝ) * (e/12) = e/2 by push_cast; ring]
      ring
    _ ≤ _ := by
      unfold C
      linarith only [Real.one_le_rpow hn (by positivity : 0 ≤ e/2)]
  refine (pow_le_pow_left₀ (zero_le_one.trans (planeLog_one_le m)) h2 2).trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast pn.le,
    show e/2 * (↑(2:ℕ) : ℝ) = e by push_cast; ring]

theorem absorb_sweep {a b : ℝ} (ha : b < a) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 1 ≤ (n:ℝ) →
      planeLog n ^ 2 * (n:ℝ)^(4/3-a) ≤ A * (n:ℝ)^(4/3-b) := by
  obtain ⟨A,hA,u⟩ := logarithmic_loss (a-b) (by linarith)
  refine ⟨A,hA,fun n hn => ?_⟩
  have h := mul_le_mul_of_nonneg_right (u n hn) (show 0 ≤ (n:ℝ)^(4/3-a) by positivity)
  rwa [mul_assoc, ← Real.rpow_add (show 0 < (n:ℝ) by linarith),
    show a-b+(4/3-a) = 4/3-b by ring] at h

end RichCircles.Quant
end
