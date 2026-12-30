module
public import QuantVectorRound
public import QuantVectorCondition

/-! Quantitative vector partition. The very large lower bound on k leaves
enough room to count ordered words. This avoids a multiset estimate. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant
open Walk Finset
open scoped Classical RealInnerProductSpace

namespace Vector

private lemma sizes {k : ℝ} (hk : tStar^200 ≤ k) :
    0 < k ∧ tStar*10^31 + 1 ≤ k ∧ k^4*tStar^3 + 2 ≤ k^5 := by
  have ht : 1 ≤ tStar := by norm_num [tStar]
  have h : tStar^4 ≤ k := (pow_le_pow_right₀ ht (by norm_num : 4 ≤ 200)).trans hk
  have h1 : 1 ≤ k := (one_le_pow₀ ht).trans h
  refine ⟨zero_lt_one.trans_le h1,(by norm_num [tStar] : tStar*10^31+1 ≤ tStar^4).trans h,?_⟩
  have hk' : tStar^3 + 2 ≤ k := (by norm_num [tStar] : tStar^3+2 ≤ tStar^4).trans h
  have h4 : 1 ≤ k^4 := one_le_pow₀ h1
  linarith only [h4,mul_le_mul_of_nonneg_left hk' (zero_le_one.trans h4)]

private lemma word_count {k : ℝ} {m B s : ℕ} (hk : tStar^200 ≤ k)
    (hm : (m : ℝ) = tStar^3) (hb : (B : ℝ) = tStar * 10^31)
    (hs : (s : ℝ) ≤ k^4*tStar^3 + 2) :
    ((B+1 : ℕ) : ℝ) * (s : ℝ)^m ≤ k^(5*tStar^3+1) := by
  obtain ⟨hp,hb',hs'⟩ := sizes hk
  rw [Nat.cast_succ,hb,Real.rpow_add hp,Real.rpow_one,mul_comm (k ^ (_ : ℝ)) k,
    ← hm,Real.rpow_mul_natCast hp.le,Real.rpow_ofNat]
  exact mul_le_mul hb' (pow_le_pow_left₀ (by positivity) (hs.trans hs') _) (by positivity) hp.le

private lemma error_bound {A d : ℝ} (ha : A ≤ 3) (hn : 0 ≤ A) (hd : 10^90 ≤ d) :
    A / d + 2 * (A / tStar) + 2 * (A / tStar) + 2 / tStar^3 ≤ 16/tStar := by
  have h1 : A / d ≤ 3 / 10^90 := (div_le_div_of_nonneg_left hn (by norm_num : (0:ℝ) < 10^90) hd).trans
    (div_le_div_of_nonneg_right ha (by norm_num))
  have h2 := div_le_div_of_nonneg_right ha (by norm_num [tStar] : 0 ≤ tStar)
  unfold tStar at *
  linarith only [h1,h2]

lemma repeat_bound {k N d J : ℝ} (hk : 0 < k) (hn : k^(6*tStar^3) ≤ N)
    (hp : N/k^4 ≤ d) (hd : 0 < d) (hs : J ≤ k^(5*tStar^3 + 1)) :
    J / d ≤ k^((5:ℝ)-tStar^3) := by
  rw [div_le_iff₀ hd]
  refine hs.trans ?_
  have h := (div_le_div_of_nonneg_right hn (pow_nonneg hk.le 4)).trans hp
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by positivity))
  rw [← mul_div_assoc,← Real.rpow_add hk,← Real.rpow_ofNat (x := k) (n := 4),
      ← Real.rpow_sub hk]
  ring_nf

end Vector

variable {P Q H : Type} [Fintype P] [Fintype Q] [Nonempty P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (G : Graph P Q)
open RichCircles.Quant.Vector

/-- One partition for a whole Hilbert-space-valued point test. Its conditional
error is measured against the centre marginal of the edge distribution. -/
theorem vector_partition {N k : ℝ} (hk : tStar^200 ≤ k) (hn : k^(6*tStar^3) ≤ N)
    (hp : N/k^4 ≤ G.dP) (hq : 10^90 ≤ G.dQ) (np : (Fintype.card P : ℝ) ≤ N)
    (r : P → H) (hr : ∀ x, ‖r x‖ ≤ 10^31) (ha : energy G r ≤ 3) :
    ∃ π : Partition Q, (π.size : ℝ) ≤ k^(5*tStar^3+1) ∧
      (π.size : ℝ) / G.dP ≤ k^((5:ℝ)-tStar^3) ∧
      G.κ.E (fun q => ‖mean G r q - conditional G π (mean G r) (π.tag q)‖^2) ≤ 16/tStar := by
  have hk' := (sizes hk).1
  have hn' := lt_of_lt_of_le (by positivity : 0 < k^(6*tStar^3)) hn
  have ht : 0 < tStar := by norm_num [tStar]
  obtain ⟨X,D,hD,d,hX⟩ := directions G hn' hk' hp (by linarith only [hq]) np r _ ht
  let m : ℕ := (4*10^48)^3
  let B : ℕ := 4*10^48*10^31
  have hm : (m : ℝ) = tStar^3 := by norm_num [m,tStar]
  have hb : (B : ℝ) = tStar*10^31 := by norm_num [B,tStar]
  obtain ⟨tag,htg⟩ := rounded_list G d ht hm hb.ge hr
  let π : Partition Q := { Label := Fin (B+1) × (Fin m → D), tag := tag }
  have hs : (π.size : ℝ) ≤ k^(5*tStar^3+1) := by
    change (Fintype.card (Fin (B+1) × (Fin m → D)) : ℝ) ≤ _
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
      Fintype.card_coe,Nat.cast_mul,Nat.cast_pow]
    exact word_count hk hm hb hD
  refine ⟨π,hs,repeat_bound hk' hn hp G.posP hs,?_⟩
  let c : Fin (B+1) × (Fin m → D) → H := fun i => code m D i.1.val i.2
  refine (conditional_best G π (mean G r) c).trans (htg.trans ?_)
  have hnA : 0 ≤ energy G r := G.μ.nonneg fun _ => sq_nonneg _
  exact (add_le_add (add_le_add hX le_rfl) le_rfl).trans (error_bound ha hnA hq)

end RichCircles.Quant
end
