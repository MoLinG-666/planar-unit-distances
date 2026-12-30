module
public import QuantSamplePairs

/-!
# Deterministic replacement for the sampling argument of Section 12

Split P into two halves. At most 2k incidences per rich centre
are lost when we count only rich centres in the two halves. The squares
of the part sizes sum to at most two thirds of the original square.
At leaves below k^(1/δ) the pair estimate is sufficient. Its cost is
linear in the size of the leaf after taking the common upper bound k^(1/δ)
for one factor of that size. No rounding or probability estimates enter.
-/
@[expose] public section
noncomputable section
namespace RichCircles.Quant

open Finset
open scoped Classical

private lemma count_cost (P : Finset ℂ) (q : ℂ) (k : ℕ) :
    count P q ≤ (k : ℝ) + heavy P k q := by
  unfold heavy
  split
  · exact le_add_of_nonneg_left (Nat.cast_nonneg k)
  next h =>
    unfold count
    rw [add_zero]
    exact_mod_cast (show (P.filter fun p => dist p q = 1).card ≤ k from
      (lt_of_not_ge (show ¬k ≤ (P.filter fun p => dist p q = 1).card from h)).le)

private lemma split_cost (P A Q : Finset ℂ) (ha : A ⊆ P) (k : ℕ) :
    (∑ q ∈ Q, heavy P k q) ≤
      ((Q.filter (Rich P k)).card : ℝ) * (2*k) +
        (∑ q ∈ Q, heavy A k q) + ∑ q ∈ Q, heavy (P \ A) k q := by
  have hcnt (q : ℂ) : count P q = count A q + count (P \ A) q := by
    have hd : Disjoint ((P \ A).filter fun x => dist x q = 1)
        (A.filter fun x => dist x q = 1) :=
      disjoint_sdiff_self_left.mono (filter_subset _ _) (filter_subset _ _)
    have hsq := congrArg (fun U : Finset ℂ => (U.filter fun x => dist x q = 1).card)
      (sdiff_union_of_subset ha)
    rw [filter_union,card_union_of_disjoint hd,add_comm] at hsq
    unfold count
    exact_mod_cast hsq.symm
  have eq : ((Q.filter (Rich P k)).card : ℝ) * (2*k) =
      ∑ q ∈ Q, if Rich P k q then (2*(k : ℝ)) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  rw [eq,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  by_cases hq : Rich P k q
  · rw [show heavy P k q = count P q from ite_eq_left hq,ite_eq_left hq,hcnt]
    linarith only [count_cost A q k,count_cost (P \ A) q k]
  · rw [show heavy P k q = 0 from ite_eq_right hq,ite_eq_right hq]
    exact add_nonneg (add_nonneg le_rfl (heavy_nonneg _ _ _)) (heavy_nonneg _ _ _)

private lemma balance (P : Finset ℂ) (hp : 2 ≤ P.card) :
    ∃ A ⊆ P, A ⊂ P ∧ P \ A ⊂ P ∧
      (A.card : ℝ) + ((P \ A).card : ℝ) = (P.card : ℝ) ∧
      3*((A.card : ℝ)^2 + ((P \ A).card : ℝ)^2) ≤ 2*(P.card : ℝ)^2 := by
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq (show P.card/2 ≤ P.card from Nat.div_le_self _ _)
  have hb : (P \ A).card = P.card - A.card := card_sdiff_of_subset hA
  have h1 : (A.card : ℝ) + ((P \ A).card : ℝ) = (P.card : ℝ) := by
    exact_mod_cast (show A.card + (P \ A).card = P.card from by omega)
  refine ⟨A,hA,⟨hA,fun ha' => ?_⟩,⟨sdiff_subset,fun hb' => ?_⟩,h1,?_⟩
  · have := card_le_card ha'
    omega
  · have := card_le_card hb'
    omega
  · have h2 : 3*(A.card : ℝ) ≤ 2*(P.card : ℝ) := by
      exact_mod_cast (show 3*A.card ≤ 2*P.card by omega)
    have h3 : 3*((P \ A).card : ℝ) ≤ 2*(P.card : ℝ) := by
      exact_mod_cast (show 3*(P \ A).card ≤ 2*P.card by omega)
    nlinarith only [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg A.card),
      mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (P \ A).card),
      congrArg (fun t => 2*(P.card : ℝ)*t) h1]

/-- The finite-family bound in the format of RichCircles.RichCircleBound gives
a scale-sensitive total incidence estimate on every finite set, including
sets too small to lie in the given richness range. -/
theorem rich_sum_aux {B δ C : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hM : ∀ (P Q : Finset ℂ) (k : ℕ), 2 ≤ k → (k : ℝ) ≤ (P.card : ℝ) ^ δ →
      (∀ q ∈ Q, Rich P k q) → (Q.card : ℝ) * (k : ℝ) ^ B ≤ C * (P.card : ℝ) ^ 2)
    (P Q : Finset ℂ) {k : ℕ} (hk : 2 ≤ k) :
    (∑ q ∈ Q, heavy P k q) * (k : ℝ)^(B-1) ≤
      6*C*(P.card : ℝ)^2 + 4*(P.card : ℝ)*(k : ℝ)^(1/δ+B-2) := by
  have k0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have k2 : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    have p0 : 0 ≤ (P.card : ℝ) := Nat.cast_nonneg _
    by_cases small : (P.card : ℝ) ≤ (k : ℝ)^(1/δ)
    · have e : (k : ℝ)^(B-1) = k * (k : ℝ)^(B-2) := by
        rw [show B - 1 = 1 + (B - 2) by ring,Real.rpow_add k0,Real.rpow_one]
      rw [e,show 1/δ + B - 2 = 1/δ + (B-2) by ring,Real.rpow_add k0]
      calc
        _ = ((k : ℝ) * (∑ q ∈ Q, heavy P k q)) * (k : ℝ)^(B-2) := by ring
        _ ≤ (4*(P.card : ℝ)^2) * (k : ℝ)^(B-2) :=
          mul_le_mul_of_nonneg_right (pair_heavy P Q hk) (Real.rpow_nonneg k0.le _)
        _ ≤ (4 * (P.card : ℝ) * (k : ℝ)^(1/δ)) * (k : ℝ)^(B-2) := by
          rw [sq, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left small
            (by positivity)) (Real.rpow_nonneg k0.le _)
        _ ≤ _ := by
          rw [mul_assoc (4*(P.card : ℝ))]
          exact le_add_of_nonneg_left (by positivity)
    · have hkδ : (k : ℝ) ≤ (P.card : ℝ)^δ := by
        rw [← Real.rpow_inv_le_iff_of_pos k0.le p0 hδ,← one_div]
        exact (lt_of_not_ge small).le
      have hp : 2 ≤ P.card := by
        have hup : 1 < (k : ℝ)^(1/δ) := Real.one_lt_rpow (by linarith) (by positivity)
        have h1 : 1 < (P.card : ℝ) := hup.trans (lt_of_not_ge small)
        exact_mod_cast h1
      obtain ⟨A,hA,ha,hb,hlin,hsq⟩ := balance P hp
      have hbound := hM P (Q.filter (Rich P k)) k hk hkδ (fun _ h => (mem_filter.mp h).2)
      have prod : (k : ℝ)*(k : ℝ)^(B-1) = (k : ℝ)^B := by
        nth_rw 1 [← Real.rpow_one (k : ℝ)]
        rw [← Real.rpow_add k0,show (1:ℝ)+(B-1)=B by ring]
      have hcost : ((Q.filter (Rich P k)).card : ℝ)*(2*k)*(k : ℝ)^(B-1)
          ≤ 2*(C*(P.card : ℝ)^2) := by
        calc
          _ = 2*(((Q.filter (Rich P k)).card : ℝ) * ((k : ℝ)*(k : ℝ)^(B-1))) := by ring
          _ ≤ _ := by rw [prod]; exact mul_le_mul_of_nonneg_left hbound (by norm_num)
      have hsplit := mul_le_mul_of_nonneg_right (split_cost P A Q hA k)
        (Real.rpow_nonneg k0.le (B-1))
      rw [add_mul,add_mul] at hsplit
      apply hsplit.trans
      apply (add_le_add (add_le_add hcost (ih A ha)) (ih (P \ A) hb)).trans
      have hlin' := congrArg (fun t : ℝ => t * (k : ℝ)^(1/δ+B-2)) hlin
      linarith only [hlin',mul_le_mul_of_nonneg_left hsq hC]

/-- Total incidence bound on the rich circles of a part. The real number
s bounds the size of P. Even an empty part needs no actual padding. -/
theorem rich_sum {B δ C : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hM : ∀ (P Q : Finset ℂ) (k : ℕ), 2 ≤ k → (k : ℝ) ≤ (P.card : ℝ) ^ δ →
      (∀ q ∈ Q, Rich P k q) → (Q.card : ℝ) * (k : ℝ) ^ B ≤ C * (P.card : ℝ) ^ 2)
    (P Q : Finset ℂ) {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hP : (P.card : ℝ) ≤ s)
    (hs : (k : ℝ) ^ (1 / δ + B - 2) ≤ s) :
    (∑ q ∈ Q, if Rich P k q then ((P.filter fun p => dist p q = 1).card : ℝ) else 0)
      ≤ (6*C+4)*s^2/(k : ℝ)^(B-1) := by
  have k0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  apply (le_div_iff₀ (Real.rpow_pos_of_pos k0 _)).mpr
  apply (rich_sum_aux hC hδ hM P Q hk).trans
  have h0 : 0 ≤ (P.card : ℝ) := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hP 2)
    (show 0 ≤ 6*C by positivity)
  have h2 := mul_le_mul hP hs (Real.rpow_nonneg k0.le _) (h0.trans hP)
  linarith only [h1,h2]

/-- Specialization when every circle of Q is k-rich in P. -/
theorem rich_sum_of_all {B δ C : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hM : ∀ (P Q : Finset ℂ) (k : ℕ), 2 ≤ k → (k : ℝ) ≤ (P.card : ℝ) ^ δ →
      (∀ q ∈ Q, Rich P k q) → (Q.card : ℝ) * (k : ℝ) ^ B ≤ C * (P.card : ℝ) ^ 2)
    (P Q : Finset ℂ) {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hP : (P.card : ℝ) ≤ s)
    (hs : (k : ℝ) ^ (1 / δ + B - 2) ≤ s) (h : ∀ q ∈ Q, Rich P k q) :
    (∑ q ∈ Q, ((P.filter fun p => dist p q = 1).card : ℝ))
      ≤ (6*C+4)*s^2/(k : ℝ)^(B-1) := by
  apply le_trans _ (rich_sum hC hδ hM P Q hk hP hs)
  apply le_of_eq
  exact sum_congr rfl fun q hq => (ite_eq_left (h q hq)).symm

end RichCircles.Quant
end
