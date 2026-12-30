module
public import SquareTail

/-! A closed form of the distribution. In the lower tail both positive
parts can be removed. In the intermediate range the integration interval
shrinks towards the diagonal direction. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Squares
open MeasureTheory Set Real Function
open scoped Classical

lemma quarterPer (t : ℝ) : Periodic (profile t) (Real.pi/2) := by
  intro θ
  simp only [profile,factor,cos_add_pi_div_two,sin_add_pi_div_two,abs_neg]
  rw [mul_comm]

lemma profileII (t a b : ℝ) : IntervalIntegrable (profile t) volume a b :=
  (by unfold profile side factor; fun_prop : Continuous (profile t)).intervalIntegrable _ _

lemma quadrant (t : ℝ) :
    survival t = 2/Real.pi * ∫ θ in (0:ℝ)..Real.pi/2, profile t θ := by
  let p := Real.pi/2
  let H := fun b => ∫ θ in (0:ℝ)..b, profile t θ
  have step (x : ℝ) : H (x+p) = H x + H p := by
    have hh : (∫ θ in x..x+p, profile t θ) = H p := by
      simpa only [H,p,zero_add] using (quarterPer t).intervalIntegral_add_eq x 0
    unfold H
    rw [← intervalIntegral.integral_add_adjacent_intervals (profileII t 0 x)
        (profileII t x (x+p)),hh]
  have he : H (2*Real.pi) = 4 * H p := by
    rw [show 2*Real.pi = p+p+p+p by unfold p; ring,step,step,step]; ring
  rw [survival,turn,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul,← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)]
  change (2*Real.pi)⁻¹ * H (2*Real.pi) = 2/Real.pi * H p
  rw [he]
  have h := pi_pos.ne'
  field_simp
  ring

def raw (a x : ℝ) := (1-a*cos x)*(1-a*sin x)
def primitive (a x : ℝ) := x - a*sin x + a*cos x + a^2/2 * (sin x)^2

lemma integrateRaw (a l r : ℝ) :
    (∫ θ in l..r, raw a θ) = primitive a r - primitive a l := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => ?_)
    ((by unfold raw; fun_prop : Continuous (raw a)).intervalIntegrable _ _)
  have h := (((hasDerivAt_id' x).sub ((Real.hasDerivAt_sin x).const_mul a)).add
    ((Real.hasDerivAt_cos x).const_mul a)).add
    (((Real.hasDerivAt_sin x).pow 2).const_mul (a^2/2))
  convert h using 1
  · rfl
  unfold raw
  push_cast
  ring

lemma firstQuadrant {x : ℝ} (hx : x ∈ Icc 0 (Real.pi/2)) : 0 ≤ cos x ∧ 0 ≤ sin x := by
  have h := pi_pos
  exact ⟨cos_nonneg_of_mem_Icc ⟨by linarith [hx.1],hx.2⟩,
    sin_nonneg_of_mem_Icc ⟨hx.1,by linarith [hx.2]⟩⟩

lemma unclipped {t x : ℝ} (hx : x ∈ Icc 0 (Real.pi/2))
    (hc : exp t/4*cos x ≤ 1) (hs : exp t/4*sin x ≤ 1) :
    profile t x = raw (exp t/4) x := by
  obtain ⟨c,s⟩ := firstQuadrant hx
  unfold profile side factor raw
  rw [abs_of_nonneg c,abs_of_nonneg s,max_eq_left (sub_nonneg.mpr hc),
      max_eq_left (sub_nonneg.mpr hs)]

theorem exactCDF {t : ℝ} (ht : t ≤ log 4) :
    frames.real {ω | X ω ≤ t} = (exp t - (exp t)^2/16)/Real.pi := by
  have ha : exp t/4 ≤ 1 := by
    have h := exp_le_exp.mpr ht
    rw [exp_log (by norm_num : (0:ℝ) < 4)] at h
    linarith
  have hp : 0 ≤ exp t/4 := by positivity
  have hi : (∫ θ in (0:ℝ)..Real.pi/2, profile t θ) =
      ∫ θ in (0:ℝ)..Real.pi/2, raw (exp t/4) θ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by positivity : (0:ℝ) ≤ Real.pi/2)]
    exact fun x hx => unclipped hx
      ((mul_le_of_le_one_right hp (Real.cos_le_one x)).trans ha)
      ((mul_le_of_le_one_right hp (Real.sin_le_one x)).trans ha)
  rw [cdf,quadrant,hi,integrateRaw]
  simp only [primitive,sin_zero,cos_zero,sin_pi_div_two,cos_pi_div_two]
  have h := pi_pos.ne'
  field_simp
  ring

theorem strictCDF (t : ℝ) :
    frames.real {ω | X ω < t} = frames.real {ω | X ω ≤ t} := by
  have h : ∀ᵐ ω ∂frames, X ω ≠ t := by simpa only [ae_iff,not_not] using atomless t
  apply measureReal_congr
  filter_upwards [h] with ω hw
  exact lt_iff_le_and_ne.trans (and_iff_left hw)

theorem exactLowerTail {r : ℝ} (hr : 0 ≤ r) :
    frames.real {ω | X ω < -r} = (exp (-r) - exp (-2*r)/16)/Real.pi := by
  rw [strictCDF,exactCDF ((neg_nonpos.mpr hr).trans (log_nonneg (by norm_num))),
      show -2*r = -r + -r by ring,exp_add,sq]

theorem emptyAbove {t : ℝ} (ht : cutoff ≤ t) : survival t = 0 := by
  have h : frames {ω | t < X ω} = 0 := by
    have a : ∀ᵐ ω ∂frames, ¬ t < X ω := by
      filter_upwards [upper] with ω hω
      exact not_lt.mpr (le_trans hω ht)
    simpa only [ae_iff,not_not] using a
  rw [← distribution,measureReal_def,h,ENNReal.toReal_zero]

def angle (t : ℝ) := arccos (4/exp t)

lemma angleBound {t : ℝ} (ht : t ≤ cutoff) : angle t ≤ Real.pi/4 := by
  rw [angle,arccos_le_pi_div_four,le_div_iff₀ (exp_pos _)]
  have h := exp_le_exp.mpr ht
  rw [cutoff,exp_log (by positivity)] at h
  have k := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2)
  linarith only [k,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

lemma angleEq {t : ℝ} (ht : log 4 ≤ t) : exp t/4 * cos (angle t) = 1 := by
  have e : 4 / exp t ≤ 1 := by
    rw [div_le_iff₀ (exp_pos _),one_mul]
    exact (log_le_iff_le_exp (by norm_num)).mp ht
  rw [angle,cos_arccos (by linarith [show 0 < 4 / exp t by positivity]) e]
  have h := (exp_pos t).ne'
  field_simp

lemma zeroArc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, f x = 0) : (∫ x in a..b, f x) = 0 := by
  rw [← intervalIntegral.integral_zero (a := a) (b := b) (μ := volume) (E := ℝ)]
  apply intervalIntegral.integral_congr
  rwa [uIcc_of_le hab]

/-- The entire middle range, including both endpoints. -/
theorem middle {t : ℝ} (hl : log 4 ≤ t) (hu : t ≤ cutoff) :
    survival t = 2/Real.pi *
      (primitive (exp t/4) (Real.pi/2-angle t) - primitive (exp t/4) (angle t)) := by
  let a := angle t
  let b := Real.pi/2-a
  have ha : 0 ≤ a := arccos_nonneg _
  have h4 : a ≤ Real.pi/4 := angleBound hu
  have hab : a ≤ b := by unfold b; linarith
  have hb : b ≤ Real.pi/2 := sub_le_self _ ha
  have hp : 0 ≤ exp t/4 := by positivity
  have he : exp t/4 * cos a = 1 := angleEq hl
  have hi (x : ℝ) (hx : a ≤ x) (hy : x ≤ Real.pi) : exp t/4 * cos x ≤ 1 :=
    (mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi ha hy hx) hp).trans_eq he
  have ho (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ a) : side (factor t (cos x)) = 0 := by
    have h : 1 ≤ exp t/4 * cos x := he.symm.trans_le (mul_le_mul_of_nonneg_left
      (cos_le_cos_of_nonneg_of_le_pi hx (by linarith [pi_pos]) hy) hp)
    exact max_eq_right (sub_nonpos.mpr (h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hp)))
  have left : (∫ θ in (0:ℝ)..a, profile t θ) = 0 := by
    apply zeroArc ha
    intro x hx
    rw [profile,ho _ hx.1 hx.2,zero_mul]
  have right : (∫ θ in b..Real.pi/2, profile t θ) = 0 := by
    apply zeroArc hb
    intro x hx
    have h := ho (Real.pi/2-x) (sub_nonneg.mpr hx.2) (by unfold b at hx; linarith [hx.1])
    rw [cos_pi_div_two_sub] at h
    rw [profile,h,mul_zero]
  have inside : (∫ θ in a..b, profile t θ) = ∫ θ in a..b, raw (exp t/4) θ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro x hx
    have h0 := ha.trans hx.1
    have h1 := hx.2.trans hb
    have h2 := hi (Real.pi/2-x) (by unfold b at hx; linarith [hx.2]) (by linarith [pi_pos])
    rw [cos_pi_div_two_sub] at h2
    exact unclipped ⟨h0,h1⟩ (hi x hx.1 (by linarith [pi_pos])) h2
  rw [quadrant,← intervalIntegral.integral_add_adjacent_intervals (profileII t 0 b)
      (profileII t b (Real.pi/2)), ← intervalIntegral.integral_add_adjacent_intervals
      (profileII t 0 a) (profileII t a b),left,right,inside,zero_add,add_zero,integrateRaw]

end RichCircles.Cuts.Squares
end
