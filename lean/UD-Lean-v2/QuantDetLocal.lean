module
public import QuantDetSupport
public import PlaceWeights
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! A placewise bound on each determinant. The signs have absolute value one,
the column potentials cancel by reversal, and the row error budget is shared
between both determinants. The factorial arises only at infinite places. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant
open NumberField Real Finset Cuts.Arithmetic
open scoped Classical

variable {K I : Type*} [Field K] {u : I → J → K}

def rowCost (v : AbsoluteValue K ℝ) (u : I → J → K) (U : I → ℝ) (V : J → ℝ) (i : I) :=
  ∑ j, |log (v (u i j)) - U i + V j|

private lemma ratio_log (v : AbsoluteValue K ℝ) (hu : ∀ i j, u i j ≠ 0)
    (U : I → ℝ) (V : J → ℝ) (i : I) (j k : J) :
    log (v (u i j / u i k)) ≤ rowCost v u U V i + (V k - V j) := by
  rw [map_div₀, log_div (v.pos (hu i j)).ne' (v.pos (hu i k)).ne']
  let e := fun l => log (v (u i l)) - U i + V l
  have h : e j - e k ≤ ∑ l, |e l| := by
    by_cases h : j = k
    · rw [h, sub_self]
      exact sum_nonneg (fun _ _ => abs_nonneg _)
    calc
      _ ≤ |e j| + |e k| := by
          rw [sub_eq_add_neg]
          exact add_le_add (le_abs_self _) (neg_le_abs _)
      _ = ∑ l ∈ ({j,k} : Finset J), |e l| := (sum_pair (f := fun l => |e l|) h).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
  change e j - e k ≤ rowCost v u U V i at h
  dsimp only [e] at h
  linarith only [h]

private lemma term_le (D : RatioMinors u) (M : Matrix D.s D.s K)
    (entry : ∀ l p, M l p = 0 ∨ M l p = u (D.rows l) p.val.1 / u (D.rows l) p.val.2)
    (hu : ∀ i j, u i j ≠ 0) (v : AbsoluteValue K ℝ) (U : I → ℝ) (V : J → ℝ)
    (σ : Equiv.Perm D.s) :
    v (((σ.sign : ℤ) : K) * ∏ p, M (σ p) p) ≤
      exp (∑ l, rowCost v u U V (D.rows l)) := by
  have sign : v ((σ.sign : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or σ.sign with hs|hs <;> simp [hs]
  rw [map_mul, sign, one_mul, map_prod]
  by_cases hn : ∀ p, M (σ p) p ≠ 0
  · have pos (p : D.s) (_ : p ∈ (univ : Finset D.s)) : 0 < v (M (σ p) p) := v.pos (hn p)
    rw [← log_le_iff_le_exp (prod_pos pos), log_prod (fun p hp => (pos p hp).ne')]
    have cancel : ∑ p : D.s, V p.val.2 = ∑ p : D.s, V p.val.1 := by
      simpa only [D.rev_eq, Prod.fst_swap] using
        (Equiv.sum_comp D.reverse (fun p : D.s => V p.val.1))
    calc
      _ ≤ ∑ p : D.s, (rowCost v u U V (D.rows (σ p)) + (V p.val.2 - V p.val.1)) := by
          refine sum_le_sum fun p _ => ?_
          rw [(entry (σ p) p).resolve_left (hn p)]
          exact ratio_log v hu U V _ _ _
      _ = _ := by
          rw [sum_add_distrib, sum_sub_distrib, cancel, sub_self, add_zero]
          exact Equiv.sum_comp σ (fun l => rowCost v u U V (D.rows l))
  · push Not at hn
    obtain ⟨p,hp⟩ := hn
    rw [prod_eq_zero (mem_univ p) (by rw [hp, map_zero])]
    exact (exp_pos _).le

/-- A convenient rational bound for the cost of adding all determinant terms. -/
theorem factorial_30_le_exp : (Nat.factorial 30 : ℝ) ≤ exp 76 := by
  have h : (2.7 : ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]
  calc
    _ ≤ (2.7 : ℝ)^76 := by norm_num [Nat.factorial]
    _ ≤ (exp 1)^76 := pow_le_pow_left₀ (by norm_num) h _
    _ = exp 76 := by rw [← exp_natCast_mul]; norm_num

variable [NumberField K]

private lemma place_sum_le {T : Type*} [Fintype T] (hT : Fintype.card T ≤ Nat.factorial 30)
    (v : Index K) (f : T → K) (b : ℝ) (hf : ∀ t, (md v).ab (f t) ≤ exp b) :
    (md v).ab (∑ t, f t) ≤ exp (arch 76 v + b) := by
  cases v with
  | inl w =>
    change w.val (∑ t, f t) ≤ exp (76 + b)
    refine (w.val.sum_le _ _).trans ?_
    refine (sum_le_sum (s := univ) (fun t _ => hf t)).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul,exp_add]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hT).trans factorial_30_le_exp)
      (exp_pos _).le
  | inr w =>
    have strong (s : Finset T) : w (∑ t ∈ s, f t) ≤ exp b := by
      induction s using Finset.induction_on with
      | empty =>
        rw [sum_empty]
        change w.val 0 ≤ _
        rw [map_zero]
        exact (exp_pos _).le
      | @insert t s ht ih =>
        rw [sum_insert ht]
        exact (w.add_le _ _).trans (max_le (hf t) ih)
    change w (∑ t, f t) ≤ exp (0 + b)
    rw [zero_add]
    exact strong univ

theorem determinant_local (D : RatioMinors u) (M : Matrix D.s D.s K)
    (entry : ∀ l p, M l p = 0 ∨ M l p = u (D.rows l) p.val.1 / u (D.rows l) p.val.2)
    (hn : M.det ≠ 0) (hu : ∀ i j, u i j ≠ 0) (v : Index K)
    (U : I → ℝ) (V : J → ℝ) :
    log ((md v).ab M.det) ≤ arch 76 v + ∑ l, rowCost (md v).ab u U V (D.rows l) := by
  rw [log_le_iff_le_exp ((md v).ab.pos hn), Matrix.det_apply']
  apply place_sum_le
  · rw [Fintype.card_perm, Fintype.card_coe]
    exact Nat.factorial_le D.small
  · exact term_le D M entry hu (md v).ab U V

end RichCircles.Quant
end
