module
public import EndFan
public import QuantExplicit

@[expose] public section
noncomputable section
namespace RichCircles.Quant
open Finset Split
open scoped Classical
set_option maxHeartbeats 800000

/-- Index the monomials of total degree at most 256 by the lengths of
successive rows of a triangular array. -/
theorem dimension_bound : depth ≤ 33153 := by
  let s : Set (Fin 2 →₀ ℕ) := {n | (n.sum fun _ e => e) ≤ 256}
  have deg (v : s) : v.val 0 + v.val 1 ≤ 256 := by
    have hv := v.property
    change (v.val.sum fun _ e => e) ≤ 256 at hv
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hv
    exact hv
  let f : s → (Σ i : Fin 257, Fin (257-i.val)) := fun v =>
    ⟨⟨v.val 0,by have := deg v; omega⟩,⟨v.val 1,by have := deg v; simp; omega⟩⟩
  have inj : Function.Injective f := by
    intro x y e
    have h0 : x.val 0 = y.val 0 := congrArg (fun w => w.fst.val) e
    have h1 : x.val 1 = y.val 1 := congrArg (fun w => w.snd.val) e
    apply Subtype.ext
    ext i
    fin_cases i
    · exact h0
    · exact h1
  let := Fintype.ofInjective f inj
  change Module.finrank ℂ (MvPolynomial.restrictSupport ℂ s) ≤ 33153
  rw [Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport ℂ s)]
  apply (Fintype.card_le_of_injective f inj).trans
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => 257-i),
    sum_tsub_distrib _ (fun i hi => (mem_range.mp hi).le), sum_range_id]
  norm_num

lemma room_for_columns {k N : ℝ} (hk : 100 ≤ k) (hn : k^(6*tStar^3) ≤ N) :
    6*(k^6)^depth ≤ N/k^9 := by
  have h : 1 ≤ k := by linarith
  have h0 : 0 < k := by linarith
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ k*(k^6)^depth*k^9 := by gcongr; linarith
    _ = k^((6*depth+10:ℕ):ℝ) := by
      rw [Real.rpow_natCast,pow_add, pow_mul]; ring
    _ ≤ k^(6*tStar^3) := by
      apply Real.rpow_le_rpow_of_exponent_le h
      have p : ((6*depth+10:ℕ):ℝ) ≤ 198928 := by
        exact_mod_cast (show 6*depth+10 ≤ 198928 by have := dimension_bound; omega)
      exact p.trans (by norm_num [tStar])
    _ ≤ N := hn

end RichCircles.Quant
end
