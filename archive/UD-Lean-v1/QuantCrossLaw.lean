module
public import QuantCrossTests

/-! Cauchy–Schwarz for the edge law and the two cancellations needed in
the cross terms. The unmarked minority test is handled one-sidedly. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Vector
open Walk Finset
open scoped Classical RealInnerProductSpace

variable {P Q H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Complete the square using the given positive upper bound for the first
variance. Neither vector nor its norm needs to be bounded pointwise. -/
lemma inner_cs {X : Type} (L : Law X) (f g : X → H) {a b : ℝ}
    (ha : 0 < a) (hf : L.E (fun x => ‖f x‖^2) ≤ a) (hg : L.E (fun x => ‖g x‖^2) ≤ b) :
    (L.E (fun x => ⟪f x,g x⟫))^2 ≤ a*b := by
  let c := L.E (fun x => ⟪f x,g x⟫)
  have pt (x : X) : 2*c*a * ⟪f x,g x⟫ ≤ c^2 * ‖f x‖^2 + a^2 * ‖g x‖^2 := by
    have h := sq_nonneg ‖c • f x - a • g x‖
    rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
      Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs] at h
    linarith only [h]
  have h := L.mono pt
  rw [Law.scale,Law.add,Law.scale,Law.scale] at h
  change 2*c*a*c ≤ _ at h
  change c^2 ≤ _
  apply le_of_mul_le_mul_left _ ha
  linarith only [h,mul_le_mul_of_nonneg_left hf (sq_nonneg c),
    mul_le_mul_of_nonneg_left hg (sq_nonneg a)]

variable [Fintype P] [Fintype Q] [Nonempty P] (G : Graph P Q) (π : Partition Q)

def pairing (r : P → H) (f : Q → H) := G.inc.E (fun e => ⟪residual G π r e,f e.2⟫)
def cross (r : P → H) (f : Q → H) := G.inc.E (fun e =>
  ⟪residual G π r e, groupMean G π e.1 f (π.tag e.2) - f e.2⟫)

lemma pairing_cs (r : P → H) (f : Q → H) {a b c : ℝ} (ha : 0 < a)
    (he : groupError G π r ≤ a) (hf : G.κ.E (fun q => ‖f q‖^2) ≤ b)
    (hc : 0 ≤ c) (hs : a*b ≤ c^2) : |pairing G π r f| ≤ c := by
  have h := (centre_mean G (fun q => ‖f q‖^2)).trans_le hf
  exact le_of_sq_le_sq (by rw [sq_abs]; exact
    (inner_cs G.inc (residual G π r) (fun e => f e.2) ha he h).trans hs) hc

lemma cross_center (r : P → H) (f : Q → H) (z : H) :
    -cross G π r f = pairing G π r (fun q => f q - z) := by
  have h : G.inc.E (fun e => ⟪residual G π r e,
      groupMean G π e.1 f (π.tag e.2) - z⟫) = 0 := by
    refine Eq.trans (G.μ.congr (g := fun _ => 0) ?_) (G.μ.const 0)
    exact fun p => group_orthogonal G π p (mean G r) (fun a => groupMean G π p f a - z)
  unfold cross pairing
  simp only [inner_sub_right,Law.sub] at h ⊢
  linarith only [h]

lemma cross_eq (r : P → H) (f : Q → H) :
    -cross G π r f = pairing G π r f := by simpa using cross_center G π r f 0

omit [Nonempty P] in
private lemma unmarked_pair (u v : P → H) (z : Q → H)
    (miss : ∀ p q, G.edge p q → ⟪u p - v p,z q⟫ = 0)
    (nonneg : ∀ p q, 0 ≤ ⟪u p - v p,z q⟫)
    (e : P × Q) : ⟪residual G π u e,z e.2⟫ ≤ ⟪residual G π v e,z e.2⟫ := by
  let q := e.2
  have hq : ⟪mean G u q,z q⟫ = ⟪mean G v q,z q⟫ := by
    simp only [mean,sum_inner,real_inner_smul_left]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : G.edge p q
    · exact congrArg (G.toP q p * ·) (sub_eq_zero.mp (by
        rw [← inner_sub_left]; exact miss _ _ h))
    · simp [Graph.toP,Graph.a,h]
  have h (s : Q) : ⟪mean G v s,z q⟫ ≤ ⟪mean G u s,z q⟫ := by
    simp only [mean,sum_inner,real_inner_smul_left]
    exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
      (sub_nonneg.mp (by rw [← inner_sub_left];exact nonneg p q)) (G.toP_nn s p)
  unfold residual
  rw [inner_sub_left,inner_sub_left,hq,groupMean_inner,groupMean_inner]
  apply sub_le_sub le_rfl
  exact div_le_div_of_nonneg_right ((G.centers e.1).mono fun s =>
    mul_le_mul_of_nonneg_left (h s) (π.ind_nn _ _)) ((G.centers e.1).nonneg (π.ind_nn _))

/-- Split the majority, marked minority and unmarked minority. Only the last
piece needs a different point test. -/
theorem cross_split (u v : P → H) (f l m z : Q → H) (dom : H)
    (split : ∀ q, f q - dom = l q + m q + z q)
    (miss : ∀ p q, G.edge p q → ⟪u p - v p,z q⟫ = 0)
    (nonneg : ∀ p q, 0 ≤ ⟪u p - v p,z q⟫) :
    -cross G π u f ≤ pairing G π u l + pairing G π u m + pairing G π v z := by
  rw [cross_center G π u f dom]
  unfold pairing
  simp only [split,inner_add_right,Law.add]
  exact add_le_add le_rfl (G.inc.mono (unmarked_pair G π u v z miss nonneg))

end RichCircles.Quant.Vector
end
