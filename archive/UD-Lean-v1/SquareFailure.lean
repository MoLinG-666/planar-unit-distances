module
public import SquareErrors

/-! Use independent row and column frames, each common to all vertices.
Compute the probability of an inconsistent edge and check its cost
against the full-line and padded-window inputs of Window. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Squares
open MeasureTheory Set Real
open scoped Classical
variable {V : Type*}

def failure (a s : ℝ) := 1 - (1 - |rowError a s|)*(1 - |colError a s|)

def inconsistent (z w : V → ℂ) (x y : V) (a s : ℝ) (p : Frame × Frame) :=
  ¬ ((hits z s x y p.1 ↔ s<a) ∧ (hits w (-s) x y p.2 ↔ ¬s<a))

private lemma correct (p : Frame → Prop) (hp : MeasurableSet {ω | p ω}) (b : Prop) :
    MeasurableSet {ω | p ω ↔ b} ∧
    frames.real {ω | p ω ↔ b} = 1 - |frames.real {ω | p ω} - bit b| := by
  by_cases e : b
  · simp only [e,iff_true,bit_of trivial]
    rw [abs_of_nonpos (sub_nonpos.mpr measureReal_le_one)]
    exact ⟨hp,by ring⟩
  · have h : {ω | p ω ↔ b} = {ω | p ω}ᶜ := by ext; simp [e]
    rw [h,measureReal_compl hp,probReal_univ,bit_not e,sub_zero,
       abs_of_nonneg measureReal_nonneg]
    exact ⟨hp.compl,rfl⟩

/-- This is an identity for the actual pair of grids. The marginal error
functions depend on the prescribed order alone. -/
theorem failureProb (z w : V → ℂ) (x y : V) {a : ℝ}
    (hz : ‖z x-z y‖ = exp (-a)) (hw : ‖w x-w y‖ = exp a) (s : ℝ) :
    (frames.prod frames).real {p | inconsistent z w x y a s p} = failure a s := by
  obtain ⟨hr,er⟩ := correct _ (hitsMeas z s x y) (s<a)
  obtain ⟨hc,ec⟩ := correct _ (hitsMeas w (-s) x y) (¬s<a)
  have hb : bit (¬s<a) = 1 - bit (s<a) := by by_cases h : s<a <;> simp [bit,h]
  rw [show {p | inconsistent z w x y a s p} =
    ({ω | hits z s x y ω ↔ s<a} ×ˢ {ω | hits w (-s) x y ω ↔ ¬s<a})ᶜ from rfl,
    measureReal_compl (hr.prod hc),probReal_univ,measureReal_prod_prod,er,ec,hb]
  change 1 - (1 - |probability z s x y - bit (s<a)|) *
    (1 - |probability w (-s) x y - (1-bit (s<a))|) = _
  rw [rowEq z hz,colEq w hw]
  rfl

lemma stepBounds (Z : Frame → ℝ) (hm : Measurable Z) (a s : ℝ) :
    0 ≤ avgStep Z a s ∧ avgStep Z a s ≤ 1 := by
  have hi := integral_mono (stepInt hm a s) (integrable_const 1)
    (fun ω => bit_le (s < a + Z ω))
  rw [integral_const,probReal_univ,one_smul] at hi
  exact ⟨integral_nonneg (fun _ => bit_nn _),hi⟩

lemma errorBounds (a s : ℝ) : |rowError a s| ≤ 1 ∧ |colError a s| ≤ 1 := by
  obtain ⟨h1,h2⟩ := stepBounds X measX a s
  obtain ⟨h3,h4⟩ := stepBounds (fun ω => -X ω) measX.neg a s
  have h5 := bit_nn (s<a)
  have h6 := bit_le (s<a)
  unfold rowError colError R W
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith

theorem failNonneg (a s : ℝ) : 0 ≤ failure a s := by
  have h := (errorBounds a s).2
  unfold failure
  exact sub_nonneg.mpr ((mul_le_of_le_one_left (sub_nonneg.mpr h)
    (sub_le_self _ (abs_nonneg _))).trans (sub_le_self _ (abs_nonneg _)))

lemma failLe (a s : ℝ) : failure a s ≤ |rowError a s| + |colError a s| := by
  unfold failure
  linarith only [mul_nonneg (abs_nonneg (rowError a s)) (abs_nonneg (colError a s))]

theorem failIntegrable (a : ℝ) : Integrable (failure a) := by
  have hr := (rowLaw a).integrable.abs
  have hc := (colLaw a).integrable.abs
  have hm : AEStronglyMeasurable (failure a) volume :=
    aestronglyMeasurable_const.sub
      ((aestronglyMeasurable_const.sub hr.aestronglyMeasurable).mul
        (aestronglyMeasurable_const.sub hc.aestronglyMeasurable))
  exact (hr.add hc).mono_nonneg hm (ae_of_all _ (failNonneg a)) (ae_of_all _ (failLe a))

theorem failFull (a : ℝ) : (∫ s, failure a s) ≤ 2 * (cutoff + 1/16) := by
  have hr := rowLaw a
  have hc := colLaw a
  have h := integral_mono (failIntegrable a) (hr.integrable.abs.add hc.integrable.abs) (failLe a)
  erw [integral_add hr.integrable.abs hc.integrable.abs,hr.absolute,hc.absolute] at h
  have e : costX ≤ cutoff + 1/16 := firstMoment
  linarith only [h,e]

theorem failTail {a h L U : ℝ} (hh : cutoff ≤ h) (hl : L+h ≤ a) (hu : a+h ≤ U) :
    (∫ s, (Icc L U)ᶜ.indicator (failure a) s) ≤ 2 * tail h := by
  let T := (Icc L U)ᶜ
  have hr := rowLaw a
  have hc := colLaw a
  have hb : T.indicator (failure a) ≤
      (fun s => T.indicator (fun t => |rowError a t|) s +
        T.indicator (fun t => |colError a t|) s) := by
    intro s; by_cases k : s ∈ T
    · simp only [indicator_of_mem k]; exact failLe _ _
    · simp [k]
  have ht : MeasurableSet T := measurableSet_Icc.compl
  have i := hr.integrable.abs.indicator ht
  have j := hc.integrable.abs.indicator ht
  have k := integral_mono ((failIntegrable a).indicator ht) (i.add j) hb
  erw [integral_add i j] at k
  exact k.trans ((add_le_add (hr.far hh hl hu) (hc.far hh hl hu)).trans_eq (two_mul _).symm)

/-- The bound can be inserted directly at the padding of the paper. -/
theorem failLogTail {a τ L U : ℝ} (hp : 0 < τ) (ht : τ ≤ 1/(4*√2))
    (hl : L + log (1/τ) ≤ a) (hu : a + log (1/τ) ≤ U) :
    (∫ s, (Icc L U)ᶜ.indicator (failure a) s) ≤ √2/2 * τ := by
  apply (failTail (logPadding hp ht).1 hl hu).trans_eq
  unfold tail
  rw [exp_neg,exp_log (one_div_pos.mpr hp),one_div,inv_inv]
  ring

end RichCircles.Cuts.Squares
end
