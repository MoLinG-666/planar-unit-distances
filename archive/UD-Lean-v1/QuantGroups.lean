module
public import QuantVector
public import QuantMedian

/-! Conditional vectors within the groups at each point. An unused label has
groupMean vector zero. It has zero contribution to every average. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Vector
open Walk Finset
open scoped Classical RealInnerProductSpace
variable {P Q H : Type} [Fintype P] [Fintype Q]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (G : Graph P Q) (π : Partition Q) (x : P)

def groupMean (v : Q → H) (a : π.Label) :=
  ((G.centers x).E (π.ind a))⁻¹ • (∑ q, (G.toQ x q * π.ind a q) • v q)

lemma groupMean_inner (v : Q → H) (a : π.Label) (w : H) :
    ⟪groupMean G π x v a,w⟫ = π.mean (G.centers x) (fun q => ⟪v q,w⟫) a := by
  unfold groupMean Partition.mean
  change _ = (∑ q, G.toQ x q * (π.ind a q * ⟪v q,w⟫)) / _
  simp only [real_inner_smul_left,sum_inner,div_eq_inv_mul,mul_assoc]

lemma groupMean_zero (v : Q → H) (a : π.Label) (w : H) :
    (G.centers x).E (fun q => π.ind a q * ⟪v q - groupMean G π x v a,w⟫) = 0 := by
  by_cases hp : 0 < (G.centers x).E (π.ind a)
  · simp only [inner_sub_left,groupMean_inner,Partition.mean,mul_sub,Law.sub,Law.right,
      mul_div_cancel₀ _ hp.ne',sub_self]
  have zero (q : Q) : G.toQ x q * π.ind a q = 0 := by
    have nn (t : Q) (_ : t ∈ univ) := mul_nonneg (G.toQ_nn x t) (π.ind_nn a t)
    exact le_antisymm ((single_le_sum nn (mem_univ q)).trans (le_of_not_gt hp)) (nn _ (mem_univ _))
  change (∑ q, G.toQ x q * (π.ind a q * _)) = 0
  simp only [← mul_assoc,zero,zero_mul,sum_const_zero]

lemma group_orthogonal (v : Q → H) (w : π.Label → H) :
    (G.centers x).E (fun q => ⟪v q - groupMean G π x v (π.tag q), w (π.tag q)⟫) = 0 := by
  calc
    _ = (G.centers x).E (fun q => ∑ a, π.ind a q * ⟪v q - groupMean G π x v a, w a⟫) := by
      apply (G.centers x).congr
      intro q
      simp [Partition.ind,ite_mul]
    _ = ∑ a, (G.centers x).E (fun q => π.ind a q * ⟪v q - groupMean G π x v a, w a⟫) :=
      (G.centers x).sum univ (fun a q => π.ind a q * ⟪v q - groupMean G π x v a, w a⟫)
    _ = 0 := sum_eq_zero fun a _ => groupMean_zero G π x v a (w a)

/-- Replacing the rounded word by its class mean can only help. -/
theorem groupMean_best (v : Q → H) (c : π.Label → H) :
    (G.centers x).E (fun q => ‖v q - groupMean G π x v (π.tag q)‖^2) ≤
      (G.centers x).E (fun q => ‖v q - c (π.tag q)‖^2) := by
  let w := fun a => groupMean G π x v a - c a
  have h (q : Q) : ‖v q - groupMean G π x v (π.tag q)‖^2 +
      2 * ⟪v q - groupMean G π x v (π.tag q), w (π.tag q)⟫ ≤ ‖v q - c (π.tag q)‖^2 := by
    rw [show v q - c (π.tag q) =
      v q - groupMean G π x v (π.tag q) + w (π.tag q) by unfold w; abel,norm_add_sq_real]
    exact le_add_of_nonneg_right (sq_nonneg _)
  simpa only [Law.add,Law.scale,group_orthogonal, mul_zero,add_zero] using (G.centers x).mono h



variable [Nonempty P]
def groupError (r : P → H) :=
  G.inc.E (fun e => ‖mean G r e.2 - groupMean G π e.1 (mean G r) (π.tag e.2)‖^2)

/-- Conditioning the class mean further on its incident point can
only decrease the integrated squared error. -/
lemma error_le (r : P → H) :
    groupError G π r ≤
    G.κ.E (fun q => ‖mean G r q - conditional G π (mean G r) (π.tag q)‖^2) := by
  rw [←centre_mean G (fun q => ‖mean G r q - conditional G π (mean G r) (π.tag q)‖^2)]
  exact G.μ.mono (fun p => groupMean_best G π p _ (conditional G π (mean G r)))

theorem group_partition {N k : ℝ} (hk : tStar^200 ≤ k) (hn : k^(6*tStar^3) ≤ N)
    (hp : N/k^4 ≤ G.dP) (hq : 10^90 ≤ G.dQ) (np : (Fintype.card P : ℝ) ≤ N)
    (r : P → H) (hr : ∀ p, ‖r p‖ ≤ 10^31) (ha : energy G r ≤ 3) :
    ∃ π : Partition Q, (π.size : ℝ) ≤ k^(5*tStar^3+1) ∧
      (π.size : ℝ) / G.dP ≤ 1/10^90 ∧ groupError G π r ≤ 16/tStar := by
  obtain ⟨p,sz,rep,err⟩ := vector_partition G hk hn hp hq np r hr ha
  have h : 10^90 ≤ k := by
    have t : (1:ℝ) ≤ tStar := by norm_num [tStar]
    exact le_trans (by norm_num [tStar] : (10:ℝ)^90 ≤ tStar^2)
      ((pow_le_pow_right₀ t (by decide : 2 ≤ (200:ℕ))).trans hk)
  refine ⟨p,sz, rep.trans ?_,(error_le _ _ _).trans err⟩
  calc
    _ ≤ k^(-(1:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [tStar])
    _ = 1/k := by rw [Real.rpow_neg_one,one_div]
    _ ≤ 1/10^90 := one_div_le_one_div_of_le (by norm_num) h

end RichCircles.Quant.Vector
end
