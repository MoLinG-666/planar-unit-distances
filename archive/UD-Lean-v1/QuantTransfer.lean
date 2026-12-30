module
public import QuantLogLoss
public import QuantPairs
public import QuantPartition

/-! The finite rich-circle inequality implies a unit-distance bound with
the claimed exponent. The sweep version uses the slack when B < 6. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant
open scoped Classical

def FiniteBound (B δ C : ℝ) : Prop :=
  ∀ (P Q : Finset ℂ) (k : ℕ), 2 ≤ k → (k : ℝ) ≤ (P.card : ℝ) ^ δ →
    (∀ q ∈ Q, Rich P k q) → (Q.card : ℝ) * (k : ℝ) ^ B ≤ C * (P.card : ℝ) ^ 2

def UnitBound (c : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ P : Finset ℂ, (unitCount P : ℝ) ≤ A * (P.card : ℝ) ^ (4/3-c)

lemma sweep_cost {B δ C a : ℝ} (hC : 0 ≤ C) (hd : 0 < δ)
    (hM : FiniteBound B δ C) (P : Finset ℂ) {k D : ℕ}
    (h : Choice P.card B δ a k D) :
    incSum P ≤ (600 + 2400*(6*C+4)) * (planeLog P.card^2 * (P.card:ℝ)^(4/3-saving B a)) := by
  have h1 := plane_count hC hd hM P h.rich h.positive h.parts h.sample
  apply h1.trans
  have hh := mul_le_mul_of_nonneg_left h.heavy (show 0 ≤ 300*(6*C+4) by positivity)
  have hl := mul_le_mul_of_nonneg_left h.light (show 0 ≤ (300:ℝ) by norm_num)
  rw [mul_left_comm (600 + 2400*(6*C+4))]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh,hl]

lemma two_count_upper (P : Finset ℂ) :
    (unitCount P : ℝ) ≤ incSum P := by
  rw [double_count]
  linarith [Nat.cast_nonneg (α:=ℝ) (unitCount P)]

theorem transfer {B δ C : ℝ} (hC : 0 ≤ C) (hd : 0 < δ)
    (hB : 3 < B) (hb : B < 6) (hs : δ < 1/B)
    (hM : FiniteBound B δ C) : UnitBound (saving B δ) := by
  obtain ⟨a,ha,hs1,hfit,hloss⟩ := extra_room hB hb hd hs
  obtain ⟨A,hA,hlog⟩ := absorb_sweep hloss
  have pa := hd.trans ha
  have pos : 0 < B := by linarith
  have hδ1 : δ < 1 := hs.trans_le (by rw [div_le_iff₀ pos]; linarith)
  have hnexp : 0 ≤ 4/3 - saving B δ := by
    unfold saving
    nlinarith only [mul_le_mul_of_nonneg_right hb.le hd.le,hδ1]
  let K := 600 + 2400*(6*C+4)
  have k0 : 0 < K := by unfold K; positivity
  let M := ((2:ℝ)^(3/a))^2
  refine ⟨max (K*A) M,lt_of_lt_of_le (mul_pos k0 hA) (le_max_left _ _), fun P => ?_⟩
  apply (two_count_upper P).trans
  by_cases hn : 1 ≤ (P.card:ℝ)
  · by_cases h : 2 ≤ (P.card:ℝ)^(a/3)
    · have hv := choose_scales hn hB hb.le hd pa hs1 hfit h
      apply (sweep_cost hC hd hM P hv).trans
      apply (mul_le_mul_of_nonneg_left (hlog _ hn) k0.le).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · have H : (P.card:ℝ) ≤ 2^(3/a) := calc
        _ = ((P.card:ℝ)^(a/3))^(3/a) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _), show a / 3 * (3 / a) = 1 by field_simp, Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) (not_le.mp h).le (by positivity)
      apply (crude P).trans
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) H 2).trans
        ((le_max_right (K*A) M).trans (le_mul_of_one_le_right
          ((mul_pos k0 hA).le.trans (le_max_left _ _)) (Real.one_le_rpow hn hnexp)))
  · have hh : P.card = 0 := Nat.eq_zero_of_not_pos (fun hp => hn (by exact_mod_cast hp))
    apply (crude P).trans
    rw [hh, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg ((mul_pos k0 hA).le.trans (le_max_left _ _)) (Real.rpow_nonneg (by norm_num) _)
end RichCircles.Quant
end
