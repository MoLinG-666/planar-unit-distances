module
public import QuantGroups
public import QuantNumBudget
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Combine three test spaces before applying the quantitative partition.
The same centre labels serve all three errors. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Vector
open Walk Finset
open scoped Classical RealInnerProductSpace
variable {P Q H F B : Type} [Fintype P] [Fintype Q]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  (G : Graph P Q) (π : Partition Q)

def pair {X : Type} (f : X → H) (g : X → F) (x : X) : WithLp 2 (H × F) :=
  WithLp.toLp 2 (f x,g x)

private lemma pair_sum {X : Type} (f : X → H) (g : X → F) (w : X → ℝ) (s : Finset X) :
    (∑ x ∈ s, w x • pair f g x) =
      WithLp.toLp 2 ((∑ x ∈ s, w x • f x),(∑ x ∈ s, w x • g x)) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; rfl
  | @insert x s hx ih =>
    simp only [sum_insert hx, ih]
    rfl

lemma mean_pair (f : P → H) (g : P → F) : mean G (pair f g) = pair (mean G f) (mean G g) :=
  funext fun q => pair_sum f g (G.toP q) univ

lemma groupMean_pair (p : P) (f : Q → H) (g : Q → F) :
    groupMean G π p (pair f g) = pair (groupMean G π p f) (groupMean G π p g) := by
  ext1 a
  unfold groupMean
  rw [pair_sum]
  rfl

def residual (r : P → H) (e : P × Q) :=
  mean G r e.2 - groupMean G π e.1 (mean G r) (π.tag e.2)

lemma residual_pair (f : P → H) (g : P → F) :
    residual G π (pair f g) = pair (residual G π f) (residual G π g) := by
  ext1 e
  unfold residual
  rw [mean_pair,groupMean_pair]
  rfl

def scaled {X : Type} (a : ℝ) (r : X → H) (x : X) := (Real.sqrt a)⁻¹ • r x
lemma scaled_norm {X : Type} (a : ℝ) (ha : 0 < a) (r : X → H) (x : X) :
    ‖scaled a r x‖^2 = a⁻¹ * ‖r x‖^2 := by
  rw [scaled,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt ha.le]

lemma mean_scaled (a : ℝ) (r : P → H) : mean G (scaled a r) = scaled a (mean G r) := by
  ext1 q
  unfold mean scaled
  rw [smul_sum]
  exact sum_congr rfl fun x _ => smul_comm _ _ _

lemma groupMean_scaled (p : P) (a : ℝ) (r : Q → H) :
    groupMean G π p (scaled a r) = scaled a (groupMean G π p r) := by
  ext1 j
  unfold groupMean scaled
  have h (q : Q) : (G.toQ p q * π.ind j q) • (Real.sqrt a)⁻¹ • r q =
      (Real.sqrt a)⁻¹ • (G.toQ p q * π.ind j q) • r q := smul_comm _ _ _
  simp only [h,← smul_sum]
  exact smul_comm _ _ _

lemma residual_scaled (a : ℝ) (r : P → H) :
    residual G π (scaled a r) = scaled a (residual G π r) := by
  ext1 e
  unfold residual
  rw [mean_scaled,groupMean_scaled]
  exact (smul_sub _ _ _).symm

variable [Nonempty P]

lemma error_pair (f : P → H) (g : P → F) :
    groupError G π (pair f g) = groupError G π f + groupError G π g := by
  change G.inc.E (fun e => ‖residual G π (pair f g) e‖^2) = _
  rw [residual_pair]
  simp only [WithLp.prod_norm_sq_eq_of_L2,pair,WithLp.toLp_fst,WithLp.toLp_snd,Law.add]
  rfl

lemma error_scaled (a : ℝ) (ha : 0 < a) (r : P → H) :
    groupError G π (scaled a r) = a⁻¹ * groupError G π r := by
  change G.inc.E (fun e => ‖residual G π (scaled a r) e‖^2) = _
  rw [residual_scaled]
  simp only [scaled_norm a ha, Law.scale]
  rfl

lemma error_nonneg (r : P → H) : 0 ≤ groupError G π r :=
  G.inc.nonneg fun _ => sq_nonneg _

omit [InnerProductSpace ℝ H] [InnerProductSpace ℝ F] in
lemma energy_pair (f : P → H) (g : P → F) :
    energy G (pair f g) = energy G f + energy G g := by
  simp only [energy,WithLp.prod_norm_sq_eq_of_L2,pair,WithLp.toLp_fst,WithLp.toLp_snd,Law.add]

lemma energy_scaled (a : ℝ) (ha : 0 < a) (r : P → H) :
    energy G (scaled a r) = a⁻¹ * energy G r := by
  simp only [energy,scaled_norm a ha,Law.scale]

/-- Bounds for the three unscaled point functions. -/
structure TestSizes (T R : ℝ) (u : P → H) (v : P → F) (w : P → B) : Prop where
  tpos : 0 < T
  rpos : 0 < R
  center : energy G u ≤ 2*T
  marked : energy G v ≤ 35*R
  tail : energy G w ≤ 16*R
  centerMax : ∀ p, ‖u p‖^2 ≤ 2*T
  markedMax : ∀ p, ‖v p‖^2 ≤ R/tau
  tailMax : ∀ p, ‖w p‖^2 ≤ 2*R/sigma

structure TestErrors (T R : ℝ) (u : P → H) (v : P → F) (w : P → B) : Prop where
  center : groupError G π u ≤ 16*T/tStar
  marked : groupError G π v ≤ 1600*R/tStar
  tail : groupError G π w ≤ 1600*R/tStar

private lemma scale_back {a e : ℝ} (ha : 0 < a) (h : a⁻¹ * e ≤ 16/tStar) :
    e ≤ 16*a/tStar := by
  rw [← div_eq_inv_mul,div_le_iff₀ ha] at h
  exact h.trans_eq (by ring)

theorem three_tests {N k T R : ℝ} (hk : tStar^200 ≤ k) (hn : k^(6*tStar^3) ≤ N)
    (hp : N/k^4 ≤ G.dP) (hq : 10^90 ≤ G.dQ) (np : (Fintype.card P : ℝ) ≤ N)
    {u : P → H} {v : P → F} {w : P → B} (s : TestSizes G T R u v w) :
    ∃ π : Partition Q, (π.size : ℝ) ≤ k^(5*tStar^3+1) ∧
      (π.size : ℝ) / G.dP ≤ 1/10^90 ∧ TestErrors G π T R u v w := by
  let r := pair (scaled T u) (pair (scaled (100*R) v) (scaled (100*R) w))
  have ht := s.tpos
  have hr := s.rpos
  have hv : 0 < 100*R := by positivity
  have h (p : P) : ‖r p‖ ≤ 10^31 := by
    have h2 : ‖r p‖^2 ≤ (10:ℝ)^62 := by
      refine le_trans ?_ vector_sizes.2.le
      simp only [r,pair,WithLp.prod_norm_sq_eq_of_L2,WithLp.toLp_fst,WithLp.toLp_snd,
        scaled_norm T ht,scaled_norm _ hv]
      have c := mul_le_mul_of_nonneg_left (s.centerMax p) (inv_nonneg.mpr ht.le)
      have m := mul_le_mul_of_nonneg_left (s.markedMax p) (inv_nonneg.mpr hv.le)
      have b := mul_le_mul_of_nonneg_left (s.tailMax p) (inv_nonneg.mpr hv.le)
      have hτ := tau_pos
      have hσ := sigma_pos
      rw [show T⁻¹*(2*T) = 2 by field_simp] at c
      rw [show (100*R)⁻¹*(R/tau) = 1/(100*tau) by field_simp] at m
      rw [show (100*R)⁻¹*(2*R/sigma) = 2/(100*sigma) by field_simp] at b
      linarith only [c,m,b]
    exact le_of_sq_le_sq (h2.trans_eq (by norm_num)) (by norm_num)
  have a : energy G r ≤ 3 := by
    simp only [r,energy_pair,energy_scaled G T ht,energy_scaled G _ hv]
    have c := mul_le_mul_of_nonneg_left s.center (inv_nonneg.mpr ht.le)
    have m := mul_le_mul_of_nonneg_left s.marked (inv_nonneg.mpr hv.le)
    have b := mul_le_mul_of_nonneg_left s.tail (inv_nonneg.mpr hv.le)
    rw [show T⁻¹*(2*T) = 2 by field_simp] at c
    rw [show (100*R)⁻¹*(35*R) = 35/100 by field_simp] at m
    rw [show (100*R)⁻¹*(16*R) = 16/100 by field_simp] at b
    linarith only [c,m,b]
  obtain ⟨π,hπ,rep,herr⟩ := group_partition G hk hn hp hq np r h a
  refine ⟨π,hπ,rep,?_⟩
  simp only [r,error_pair,error_scaled G π T ht,error_scaled G π _ hv] at herr
  have c := mul_nonneg (inv_nonneg.mpr ht.le) (error_nonneg G π u)
  have m := mul_nonneg (inv_nonneg.mpr hv.le) (error_nonneg G π v)
  have b := mul_nonneg (inv_nonneg.mpr hv.le) (error_nonneg G π w)
  refine ⟨scale_back ht (by linarith only [herr,m,b]),?_,?_⟩
  · exact (scale_back (e := groupError G π v) hv (by linarith only [herr,c,b])).trans_eq
      (by ring)
  · exact (scale_back (e := groupError G π w) hv (by linarith only [herr,c,m])).trans_eq
      (by ring)

end RichCircles.Quant.Vector
end
