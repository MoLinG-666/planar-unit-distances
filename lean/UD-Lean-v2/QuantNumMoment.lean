module
public import QuantNumClip

@[expose] public section
noncomputable section
namespace RichCircles.Quant
set_option maxHeartbeats 800000

open Cuts Cuts.Squares MeasureTheory Set Real
open scoped Classical

/-! ## A.2. Signed and absolute means for the actual square law

Fix an angle, and let A and B be the larger and the smaller absolute
direction cosines. The nonnegative variable log(4/A) - X has an
explicit survival function. A single layer integral gives its mean.
-/

namespace Moment

def A (θ : ℝ) := max |cos θ| |sin θ|
def B (θ : ℝ) := min |cos θ| |sin θ|
def r (θ : ℝ) := B θ/A θ
def M (θ : ℝ) := log (4/A θ)

lemma trig (θ : ℝ) : A θ ^ 2 + B θ ^ 2 = 1 := by
  unfold A B
  rcases le_total |cos θ| |sin θ| with h|h
  · rw [max_eq_right h,min_eq_left h,add_comm]
    exact directionSq θ
  · rw [max_eq_left h,min_eq_right h]
    exact directionSq θ

lemma Ap (θ : ℝ) : 0 < A θ := by
  have z : 0 ≤ B θ := le_min (abs_nonneg _) (abs_nonneg _)
  have t : B θ ≤ A θ := (min_le_left _ _).trans (le_max_left _ _)
  by_contra! h
  have n : B θ = 0 := le_antisymm (t.trans h) z
  have n' : A θ = 0 := le_antisymm h (z.trans t)
  have v := trig θ
  rw [n,n'] at v
  norm_num at v

lemma bounds (θ : ℝ) : 0 ≤ r θ ∧ r θ ≤ 1 := by
  refine ⟨div_nonneg (le_min (abs_nonneg _) (abs_nonneg _)) (Ap θ).le,?_⟩
  exact (div_le_one (Ap θ)).mpr ((min_le_left _ _).trans (le_max_left _ _))

lemma height (θ : ℝ) : M θ = log 4 + log (1+(r θ)^2)/2 := by
  have hp := Ap θ
  have ha : 0 < 1+(r θ)^2 := by positivity
  have hs : (1+(r θ)^2)*(A θ)^2 = 1 := by
    unfold r
    rw [div_pow,add_mul,one_mul,div_mul_cancel₀ _ (by positivity)]
    exact trig θ
  have e := congrArg Real.log hs
  rw [Real.log_mul ha.ne' (by positivity),Real.log_pow,Real.log_one] at e
  push_cast at e
  rw [M,Real.log_div (by norm_num) hp.ne']
  linarith only [e]

lemma factor_eq (θ t : ℝ) :
    exp (M θ - t) / 4 * A θ = exp (-t) ∧
    exp (M θ - t) / 4 * B θ = r θ*exp (-t) := by
  have hp := Ap θ
  rw [sub_eq_add_neg,exp_add,M,exp_log (by positivity),r]
  constructor <;> field_simp

lemma profile_eq (θ t : ℝ) (ht : 0 ≤ t) :
    1-profile (M θ-t) θ = (1+r θ)*exp (-t) - r θ*exp (-2*t) := by
  have aux (s : ℝ) : profile s θ =
      side (exp s / 4 * A θ) * side (exp s / 4 * B θ) := by
    unfold profile factor A B
    rcases le_total |cos θ| |sin θ| with h|h
    · rw [max_eq_right h,min_eq_left h,mul_comm]
    · rw [max_eq_left h,min_eq_right h]
  have he : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have he' : r θ*exp (-t) ≤ 1 := (mul_le_of_le_one_left
    (exp_pos _).le (bounds θ).2).trans he
  rw [aux,(factor_eq θ t).1,(factor_eq θ t).2,side,side,
    max_eq_left (sub_nonneg.mpr he),max_eq_left (sub_nonneg.mpr he'),
    show -2*t = -t + -t by ring,exp_add]
  ring

lemma cond_upper (θ : ℝ) : ∀ᵐ p ∂translations, X (θ,p) ≤ M θ := by
  filter_upwards [good_ae] with p hp
  by_contra! hx
  have hs := (testLt θ _ hp).mp hx
  have h : exp (M θ)/4 * A θ = 1 := by simpa using (factor_eq θ 0).1
  unfold A at h
  unfold factor at hs
  rcases le_total |cos θ| |sin θ| with hn|hn
  · rw [max_eq_right hn] at h
    linarith only [hs.2,h,hp.2.2]
  · rw [max_eq_left hn] at h
    linarith only [hs.1,h,hp.1.2]

lemma deficit_tail (θ t : ℝ) (ht : 0 ≤ t) :
    translations.real {p | t < M θ - X (θ,p)} =
      (1+r θ)*exp (-t)-r θ*exp (-2*t) := by
  have hm : Measurable (fun p : Shift => X (θ,p)) :=
    measX.comp (measurable_const.prodMk measurable_id)
  have hs : MeasurableSet {p | M θ-t < X (θ,p)} := measurableSet_lt measurable_const hm
  have he : {p | t < M θ-X (θ,p)} =ᵐ[translations] {p | M θ-t < X (θ,p)}ᶜ := by
    filter_upwards [noTie θ (M θ-t)] with p hp
    change t < M θ-X (θ,p) ↔ ¬ M θ-t < X (θ,p)
    rw [not_lt]
    constructor
    · intro h; linarith
    · intro h; linarith only [lt_of_le_of_ne h hp]
  rw [measureReal_congr he,measureReal_compl hs,probReal_univ,← probBit translations hs,
    conditional,profile_eq θ t ht]

lemma integral_exps (u : ℝ) :
    (∫ t : ℝ in Ioi 0, (1+u)*exp (-t) - u*exp (-2*t)) = 1 + u/2 := by
  have h : Integrable (fun t : ℝ => (1+u)*exp (-t)) (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_neg_Ioi 0).const_mul _
  have h' : Integrable (fun t : ℝ => u*exp (-2*t)) (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ)<0) 0).const_mul _
  rw [integral_sub h h',integral_const_mul,integral_const_mul,
    integral_exp_neg_Ioi_zero,integral_exp_mul_Ioi (by norm_num : (-2:ℝ)<0)]
  rw [mul_zero,exp_zero]
  ring

lemma cond_mean (θ : ℝ) (hi : Integrable (fun p => X (θ,p)) translations) :
    (∫ p, X (θ,p) ∂translations) = gridMean (r θ) := by
  have v : (∫ p, M θ - X (θ,p) ∂translations) = 1+r θ/2 := by
    have hd : Integrable (fun p => M θ - X (θ,p)) translations :=
      (integrable_const _).sub hi
    have h0 : ∀ᵐ p ∂translations, 0 ≤ M θ - X (θ,p) := by
      filter_upwards [cond_upper θ] with p h using sub_nonneg.mpr h
    rw [hd.integral_eq_integral_meas_lt h0,← integral_exps]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact deficit_tail θ t (show 0 < t from ht).le
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,height] at v
  unfold gridMean
  linarith only [v]



lemma gridMean_upper (θ : ℝ) : gridMean (r θ) ≤ 0.389 := by
  have hr := bounds θ
  have hp : 0 < 1+(r θ)^2 := by positivity
  rw [gridMean,Real.log_four_eq]
  nlinarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos hp]

theorem signed :
    0 ≤ (∫ ω, X ω ∂frames) ∧ (∫ ω, X ω ∂frames) < 0.39 := by
  rw [integral_prod X integrableX]
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [integrableX.prod_right_ae] with θ h
    rw [cond_mean θ h]
    exact (gridMean_bounds (bounds θ).1 (bounds θ).2).1
  · have hi : (∫ θ, (∫ p, X (θ,p) ∂translations) ∂turn) ≤
        (∫ _ : ℝ, (0.389:ℝ) ∂turn) := by
      apply integral_mono_ae integrableX.integral_prod_left (integrable_const _)
      filter_upwards [integrableX.prod_right_ae] with θ h
      rw [cond_mean θ h]
      exact gridMean_upper θ
    rw [integral_const,probReal_univ,one_smul] at hi
    exact hi.trans_lt (by norm_num)

lemma negative_int : Integrable (fun ω => max 0 (-X ω)) frames :=
  (integrable_const _).sup integrableX.neg

/-- Expected loss of an ideal agreement in a single coordinate. -/
theorem negative : (∫ ω, max 0 (-X ω) ∂frames) ≤ √2/4 := by
  have h₀ : 0 ≤ᵐ[frames] fun ω => max 0 (-X ω) :=
    ae_of_all _ (fun _ => le_max_left _ _)
  rw [negative_int.integral_eq_integral_meas_lt h₀]
  have hi : Integrable (fun t : ℝ => √2 / 4 * exp (-t)) (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_neg_Ioi 0).const_mul _
  apply le_trans (b := ∫ t : ℝ in Ioi 0, √2 / 4 * exp (-t))
  · refine integral_mono_of_nonneg (ae_of_all _ (fun _ => measureReal_nonneg)) hi ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have he : {ω | t < max 0 (-X ω)} = {ω | X ω < -t} := by
      ext ω
      change t < max 0 (-X ω) ↔ X ω < -t
      rw [lt_max_iff,or_iff_right (not_lt_of_ge (show 0 < t from ht).le)]
      constructor <;> intro h <;> linarith
    rw [he]
    exact strictLowerTail t
  rw [integral_const_mul,integral_exp_neg_Ioi_zero,mul_one]

lemma abs_split : (fun ω => |X ω|) = fun ω => X ω + 2*max 0 (-X ω) := by
  funext ω
  rcases le_total (X ω) 0 with h|h
  · rw [abs_of_nonpos h,max_eq_right (neg_nonneg.mpr h)]
    ring
  · rw [abs_of_nonneg h,max_eq_left (neg_nonpos.mpr h)]
    ring

theorem absolute : (∫ ω, |X ω| ∂frames) < 1.1 := by
  rw [abs_split,integral_add integrableX (negative_int.const_mul 2),integral_const_mul]
  exact lt_of_le_of_lt (by linarith only [negative] :
     (∫ ω, X ω ∂frames) + 2*(∫ ω, max 0 (-X ω) ∂frames) ≤
       (∫ ω, X ω ∂frames) + √2/2) (grid_absolute signed.2.le).1

theorem actual_kernel (w : ℝ) :
    0 ≤ (Squares.kernel w).mean ∧ (Squares.kernel w).mean < 0.39 ∧
    (Squares.kernel w).cost ≤ 1.1 :=
  ⟨signed.1,signed.2,absolute.le⟩

/-- The path calculation at every infinite place now has no assumed
displacement estimates. Both rectangle thresholds are arbitrary. -/
theorem clipped_path {V : Type*} {z w : V → ℂ} {x q y : V} {j : Jump}
    (D : Distances z w x q y j) (hc : j.c = Real.log 2) (L R : ℝ) :
    (∫ s, (Distances.switch z w x q y L s + Distances.switch z w x q y R s)) +
      Clipping.defect j L R ≤ 2*j.base + √2*exp (-100) +
        6*bit (¬(L+100 ≤ j.a ∧ L+100 ≤ j.b ∧ j.a+100 ≤ R ∧ j.b+100 ≤ R)) :=
  Clipping.integral_square D hc L R signed.1 absolute.le


/-- Full-line and padded-tail estimates for the actual inconsistency
probability in the two independent square grids. -/
lemma failure_full (a : ℝ) : (∫ s, Squares.failure a s) ≤ 2.2 := by
  have hr := rowLaw a
  have hc := colLaw a
  have h := integral_mono (failIntegrable a) (hr.integrable.abs.add hc.integrable.abs) (failLe a)
  erw [integral_add hr.integrable.abs hc.integrable.abs,hr.absolute,hc.absolute] at h
  have e : costX < 1.1 := absolute
  linarith only [h,e]

lemma failure_tail {a L R : ℝ} (h : L+100 ≤ a) (h' : a+100 ≤ R) :
    (∫ s, (Icc L R)ᶜ.indicator (Squares.failure a) s) ≤ √2/2*exp (-100) := by
  apply (failTail (by linarith [Cuts.Arithmetic.cutoffBound]) h h').trans_eq
  unfold Squares.tail
  ring

/-- Negative score occurs exactly when neither coordinate agrees. -/
def misses (a s : ℝ) := (1-R a s)*(1-Squares.W a s)

lemma misses_eq {V : Type*} (z w : V → ℂ) (x y : V) {a : ℝ}
    (hz : ‖z x-z y‖ = exp (-a)) (hw : ‖w x-w y‖ = exp a) (s : ℝ) :
    (frames.prod frames).real
      {p | ¬hits z s x y p.1 ∧ ¬hits w (-s) x y p.2} = misses a s := by
  change (frames.prod frames).real
    ({ω | hits z s x y ω}ᶜ ×ˢ {ω | hits w (-s) x y ω}ᶜ) = _
  rw [measureReal_prod_prod,measureReal_compl (hitsMeas _ _ _ _),
    measureReal_compl (hitsMeas _ _ _ _),probReal_univ]
  change (1-probability z s x y)*(1-probability w (-s) x y) = _
  rw [rowEq z hz,colEq w hw,misses]

lemma miss_bound (a s : ℝ) : 0 ≤ misses a s ∧
    misses a s ≤ (|rowError a s|-rowError a s)/2 + (|colError a s|-colError a s)/2 := by
  have hu : 0 ≤ R a s ∧ R a s ≤ 1 := stepBounds X measX a s
  have hv : 0 ≤ Squares.W a s ∧ Squares.W a s ≤ 1 := by
    obtain ⟨v,w⟩ := stepBounds (fun ω => -X ω) measX.neg a s
    unfold Squares.W
    exact ⟨sub_nonneg.mpr w,sub_le_self _ v⟩
  refine ⟨mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hv.2),?_⟩
  unfold misses rowError colError
  by_cases l : s < a
  · rw [bit_of l,sub_self,sub_zero,abs_of_nonneg hv.1,abs_of_nonpos (sub_nonpos.mpr hu.2)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hu.2) (sub_le_self _ hv.1)).trans_eq
      (by ring)
  · rw [bit_not l,sub_zero,sub_zero,abs_of_nonneg hu.1,abs_of_nonpos (sub_nonpos.mpr hv.2)]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr hv.2) (sub_le_self _ hu.1)).trans_eq
      (by ring)

lemma error_negative {a : ℝ} {e : ℝ → ℝ} (h : ErrorLaw a e) :
    Integrable (fun s => (|e s|-e s)/2) ∧
    (∫ s, (|e s|-e s)/2) ≤ √2/4 := by
  refine ⟨(h.integrable.abs.sub h.integrable).div_const 2,?_⟩
  rw [integral_div,integral_sub h.integrable.abs h.integrable,h.absolute,h.signed,costX,meanX]
  rw [abs_split,integral_add integrableX (negative_int.const_mul 2),integral_const_mul]
  linarith only [negative]

theorem misses_integral (a : ℝ) :
    Integrable (misses a) ∧ (∫ s, misses a s) ≤ 0.71 := by
  have hr := error_negative (rowLaw a)
  have hc := error_negative (colLaw a)
  have ht : AEStronglyMeasurable (fun s : ℝ => bit (s<a)) volume := by
    have hm : MeasurableSet {s : ℝ | s<a} := measurableSet_Iio
    exact (measurable_const.ite hm measurable_const).aestronglyMeasurable
  have hm : AEStronglyMeasurable (misses a) volume := by
    have h₁ : AEStronglyMeasurable (R a) volume := by
      have he : R a = rowError a + (fun s => bit (s<a)) := by
        funext s; simp only [Pi.add_apply,rowError,sub_add_cancel]
      rw [he]
      exact (rowLaw a).integrable.aestronglyMeasurable.add ht
    have h₂ : AEStronglyMeasurable (Squares.W a) volume := by
      have he : Squares.W a = colError a + ((fun _ : ℝ => (1:ℝ)) - (fun s => bit (s<a))) := by
        funext s; simp only [Pi.add_apply,Pi.sub_apply,colError,sub_add_cancel]
      rw [he]
      exact (colLaw a).integrable.aestronglyMeasurable.add
        (aestronglyMeasurable_const.sub ht)
    exact (aestronglyMeasurable_const.sub h₁).mul (aestronglyMeasurable_const.sub h₂)
  have hi := (hr.1.add hc.1).mono_nonneg hm
    (ae_of_all _ (fun s => (miss_bound a s).1)) (ae_of_all _ (fun s => (miss_bound a s).2))
  refine ⟨hi,?_⟩
  have h := integral_mono hi (hr.1.add hc.1) (fun s => (miss_bound a s).2)
  erw [integral_add hr.1 hc.1] at h
  linarith only [h,hr.2,hc.2,sqrt_two_bound]

theorem signed_score (a : ℝ) :
    Integrable (fun s => R a s+Squares.W a s-1) ∧
      (∫ s, R a s+Squares.W a s-1) = 2*meanX := by
  have eq : (fun s => R a s+Squares.W a s-1) = fun s => rowError a s+colError a s := by
    funext s
    unfold rowError colError
    ring
  have hr := rowLaw a
  have hc := colLaw a
  rw [eq,integral_add hr.integrable hc.integrable,hr.signed,hc.signed,←two_mul]
  exact ⟨hr.integrable.add hc.integrable,rfl⟩

end Moment

end RichCircles.Quant
end
