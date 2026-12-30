module
public import SquareRotation

/-! A dimensionless random shift on one fixed probability space. Defining
the reciprocal first avoids division by either direction cosine. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Squares
open MeasureTheory Set Real
open scoped Classical

def denom (θ : ℝ) (p : Shift) := max (|cos θ|/p.1) (|sin θ|/p.2)
def X (ω : Frame) := log (4 / denom ω.1 ω.2)

theorem measX : Measurable X := by
  have hc : Measurable (fun ω : Frame => |cos ω.1|) :=
    (by fun_prop : Continuous (fun ω : Frame => |cos ω.1|)).measurable
  have hs : Measurable (fun ω : Frame => |sin ω.1|) :=
    (by fun_prop : Continuous (fun ω : Frame => |sin ω.1|)).measurable
  have hd : Measurable (fun ω : Frame => denom ω.1 ω.2) :=
    (hc.div measurable_snd.fst).sup (hs.div measurable_snd.snd)
  exact (measurable_const.div hd).log

def good (p : Shift) := p.1 ∈ Ioc (0:ℝ) 1 ∧ p.2 ∈ Ioc (0:ℝ) 1

lemma good_ae : ∀ᵐ p ∂translations, good p := by
  have hu : ∀ᵐ x ∂unitLaw, x ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  exact (Measure.quasiMeasurePreserving_fst.ae hu).and
    (Measure.quasiMeasurePreserving_snd.ae hu)

lemma directionSq (θ : ℝ) : |cos θ|^2 + |sin θ|^2 = 1 := by
  rw [sq_abs,sq_abs,add_comm,Real.sin_sq_add_cos_sq]

lemma denomBound (θ : ℝ) {p : Shift} (hp : good p) :
    1 ≤ √2 * denom θ p := by
  have c : |cos θ| ≤ denom θ p :=
    (le_div_iff₀ hp.1.1 |>.mpr (mul_le_of_le_one_right (abs_nonneg _) hp.1.2)).trans
      (le_max_left _ _)
  have s : |sin θ| ≤ denom θ p :=
    (le_div_iff₀ hp.2.1 |>.mpr (mul_le_of_le_one_right (abs_nonneg _) hp.2.2)).trans
      (le_max_right _ _)
  have h1 := pow_le_pow_left₀ (abs_nonneg _) c 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) s 2
  have hx : 0 ≤ denom θ p := (abs_nonneg _).trans c
  have hs : 1 ≤ (√2 * denom θ p)^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [h1,h2,directionSq θ]
  nlinarith only [hs,show 0 ≤ √2 * denom θ p by positivity]

lemma denomPos (θ : ℝ) {p : Shift} (hp : good p) : 0 < denom θ p := by
  by_contra! h
  linarith only [denomBound θ hp,mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 2) h]

def cutoff := log (4 * √2)
lemma cutoff0 : 0 ≤ cutoff :=
  Real.log_nonneg (by linarith [Real.one_le_sqrt.mpr (by norm_num : (1:ℝ) ≤ 2)])

theorem upperAt (θ : ℝ) {p : Shift} (hp : good p) : X (θ,p) ≤ cutoff := by
  apply log_le_log (div_pos (by norm_num) (denomPos θ hp))
  rw [div_le_iff₀ (denomPos θ hp),mul_assoc]
  linarith only [denomBound θ hp]

theorem upper : ∀ᵐ ω ∂frames, X ω ≤ log (4 * √2) := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae good_ae] with ω h
  exact upperAt ω.1 h

lemma testLt (θ t : ℝ) {p : Shift} (hp : good p) :
    t < X (θ,p) ↔ factor t (cos θ) < p.1 ∧ factor t (sin θ) < p.2 := by
  have aux (a u : ℝ) (h : 0 < u) :
      |a| / u < 4 / exp t ↔ factor t a < u := by
    rw [div_lt_div_iff₀ h (exp_pos t)]
    unfold factor
    constructor <;> intro k <;> linarith
  change t < log (4 / denom θ p) ↔ _
  rw [lt_log_iff_exp_lt (div_pos (by norm_num) (denomPos θ hp)),
    lt_div_iff₀ (denomPos θ hp),mul_comm,← lt_div_iff₀ (exp_pos t),
    denom,max_lt_iff,aux _ _ hp.1.1,aux _ _ hp.2.1]

lemma testLe (θ t : ℝ) {p : Shift} (hp : good p) :
    t ≤ X (θ,p) ↔ factor t (cos θ) ≤ p.1 ∧ factor t (sin θ) ≤ p.2 := by
  have aux (a u : ℝ) (h : 0 < u) :
      |a| / u ≤ 4 / exp t ↔ factor t a ≤ u := by
    rw [div_le_div_iff₀ h (exp_pos t)]
    unfold factor
    constructor <;> intro k <;> linarith
  change t ≤ log (4 / denom θ p) ↔ _
  rw [le_log_iff_exp_le (div_pos (by norm_num) (denomPos θ hp)),
    le_div_iff₀ (denomPos θ hp),mul_comm,← le_div_iff₀ (exp_pos t),
    denom,max_le_iff,aux _ _ hp.1.1,aux _ _ hp.2.1]

lemma available {a : ℝ} (ha : 0 ≤ a) :
    (∫ u, bit (a < u) ∂unitLaw) = side a := by
  have e : {u : ℝ | a < u} ∩ Ioc 0 1 = Ioc a 1 := by
    ext u
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,ha.trans_lt h.1,h.2⟩⟩
  have hm : MeasurableSet {u : ℝ | a < u} := measurableSet_Ioi
  rw [probBit unitLaw hm,unitLaw,measureReal_restrict_apply hm,e,Real.volume_real_Ioc,side]

lemma avoid (a : ℝ) : ∀ᵐ u ∂unitLaw, u ≠ a := by
  rw [ae_iff]
  simp only [not_not, ofPred_eq_eq_singleton,unitLaw]
  exact measure_mono_null (by intro x hx; exact hx) (measure_singleton a)

lemma conditional (θ t : ℝ) :
    (∫ p, bit (t < X (θ,p)) ∂translations) = profile t θ := by
  let a := factor t (cos θ)
  let b := factor t (sin θ)
  have eq : (fun p => bit (t < X (θ,p))) =ᵐ[translations]
      (fun p => bit (a < p.1) * bit (b < p.2)) := by
    filter_upwards [good_ae] with p hp
    rw [testLt θ t hp,bitAnd]
  rw [integral_congr_ae eq,integral_prod_mul (fun u => bit (a < u)) (fun u => bit (b < u)),
      available (factor0 t (cos θ)),available (factor0 t (sin θ))]
  rfl

lemma noTie (θ t : ℝ) : ∀ᵐ p ∂translations, X (θ,p) ≠ t := by
  filter_upwards [good_ae,Measure.quasiMeasurePreserving_fst.ae (avoid (factor t (cos θ))),
    Measure.quasiMeasurePreserving_snd.ae (avoid (factor t (sin θ)))] with p hp u v
  intro he
  have h := (testLe θ t hp).mp he.ge
  have k : t < X (θ,p) := (testLt θ t hp).mpr
    ⟨lt_of_le_of_ne h.1 (Ne.symm u),lt_of_le_of_ne h.2 (Ne.symm v)⟩
  exact k.ne he.symm

theorem atomless (t : ℝ) : frames {ω | X ω = t} = 0 := by
  rw [frames, Measure.prod_apply (measurableSet_eq_fun measX measurable_const)]
  have h (θ : ℝ) : translations (Prod.mk θ ⁻¹' {ω | X ω = t}) = 0 := by
    simpa only [ae_iff,not_not,Set.preimage_ofPred_eq] using noTie θ t
  simp_rw [h]
  simp

theorem distribution (t : ℝ) :
    frames.real {ω | t < X ω} = survival t := by
  have hm : MeasurableSet {ω | t < X ω} := measurableSet_lt measurable_const measX
  rw [← probBit frames hm,integral_prod _ (bitInt frames hm)]
  simp_rw [conditional]
  rfl

theorem cdf (t : ℝ) :
    frames.real {ω | X ω ≤ t} = 1 - survival t := by
  rw [show {ω | X ω ≤ t} = {ω | t < X ω}ᶜ by ext; simp,
      measureReal_compl (measurableSet_lt measurable_const measX),probReal_univ,distribution]

variable {V : Type*}
theorem row (z : V → ℂ) (s u : ℝ) (x y : V) (hd : ‖z x-z y‖ = exp (-u)) :
    probability z s x y = frames.real {ω | s < u+X ω} := by
  rw [collision z s u x y hd, ← distribution]
  congr 1; ext ω; simp [sub_lt_iff_lt_add']

theorem column (w : V → ℂ) (s d : ℝ) (x y : V) (hd : ‖w x-w y‖ = exp d) :
    probability w (-s) x y = frames.real {ω | d-X ω < s} := by
  rw [collision w (-s) (-d) x y (by simpa using hd), ← distribution]
  congr 1; ext ω; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith

end RichCircles.Cuts.Squares
end
