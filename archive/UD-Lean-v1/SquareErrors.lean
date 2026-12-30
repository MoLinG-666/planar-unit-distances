module
public import SquareTail

/-! Errors of actual finite-mesh collision probabilities relative to ideal
steps. Both signs are checked. For columns the ideal test includes the
endpoint, as it is the complement of s < a. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Squares
open MeasureTheory Set Real
open scoped Classical

def avgStep (Z : Frame → ℝ) (a s : ℝ) :=
  ∫ ω, bit (s < a + Z ω) ∂frames

def R (a s : ℝ) := avgStep X a s
def W (a s : ℝ) := 1 - avgStep (fun ω => -X ω) a s

variable {V : Type*}

theorem rowEq (z : V → ℂ) {u : ℝ} {x y : V} (hd : ‖z x - z y‖ = exp (-u)) (s : ℝ) :
    probability z s x y = R u s := by
  rw [row z s u x y hd,R,avgStep,probBit (p := fun ω => s < u + X ω) frames
    (measurableSet_lt measurable_const (measurable_const.add measX))]

theorem colEq (w : V → ℂ) {d : ℝ} {x y : V} (hd : ‖w x - w y‖ = exp d) (s : ℝ) :
    probability w (-s) x y = W d s := by
  have hm : MeasurableSet {ω | s < d + -X ω} :=
    measurableSet_lt measurable_const (measurable_const.add measX.neg)
  have he : {ω | d-X ω < s} =ᵐ[frames] {ω | s < d + -X ω}ᶜ := by
    have hh : ∀ᵐ ω ∂frames, X ω ≠ d-s := by
      simpa only [ae_iff,not_not] using atomless (d-s)
    filter_upwards [hh] with ω h
    change d-X ω < s ↔ ¬ s < d + -X ω
    constructor
    · intro k; linarith
    · intro k; rcases h.lt_or_gt with hh|hh <;> linarith
  rw [column w s d x y hd,measureReal_congr he,measureReal_compl hm,probReal_univ,
    W,avgStep,probBit frames hm]

lemma stepInt {Z : Frame → ℝ} (hm : Measurable Z) (a s : ℝ) :
    Integrable (fun ω => bit (s < a + Z ω)) frames :=
  bitInt frames (measurableSet_lt measurable_const (measurable_const.add hm))

lemma stepGap {Z : Frame → ℝ} (hm : Measurable Z) (a s : ℝ) :
    avgStep Z a s - bit (s < a) = ∫ ω, delta (a+Z ω) a s ∂frames := by
  rw [avgStep,delta_eq]
where
  delta_eq : (∫ ω, delta (a+Z ω) a s ∂frames) =
      (∫ ω, bit (s < a + Z ω) ∂frames) - bit (s < a) := by
    unfold delta
    rw [integral_sub (stepInt hm _ _) (integrable_const _),integral_const,
      probReal_univ,one_smul]

lemma stepNorm {Z : Frame → ℝ} (hm : Measurable Z) (a s : ℝ) :
    |avgStep Z a s - bit (s < a)| = mismatch frames Z a s := by
  rw [stepGap hm]
  unfold mismatch
  simp only [Real.norm_eq_abs]
  by_cases h : s < a
  · have hn (ω : Frame) : delta (a + Z ω) a s ≤ 0 := by
      rw [delta,bit_of h]; exact sub_nonpos.mpr (bit_le _)
    simp_rw [abs_of_nonpos (integral_nonpos hn),abs_of_nonpos (hn _),integral_neg]
  · have hp (ω : Frame) : 0 ≤ delta (a + Z ω) a s := by
      rw [delta,bit_not h,sub_zero]; exact bit_nn _
    simp_rw [abs_of_nonneg (integral_nonneg (f := fun ω => delta (a+Z ω) a s) hp),abs_of_nonneg (hp _)]

lemma stepArea {Z : Frame → ℝ} (hm : Measurable Z) (hi : Integrable Z frames) (a : ℝ) :
    Integrable (fun s => avgStep Z a s - bit (s<a)) ∧
      (∫ s, avgStep Z a s - bit (s<a)) = ∫ ω, Z ω ∂frames := by
  have hh : Integrable (Function.uncurry (fun ω s => delta (a+Z ω) a s)) (frames.prod volume) :=
    slab (measurable_const.add hm) measurable_const
      (((integrable_const a).add hi).sub (integrable_const a))
  simp_rw [stepGap hm]
  refine ⟨hh.integral_prod_right,?_⟩
  rw [← integral_integral_swap hh]
  simp_rw [(stepIntegral _ _).2,add_sub_cancel_left]

def meanX := ∫ ω, X ω ∂frames
def costX := ∫ ω, |X ω| ∂frames

/-- Signed area, absolute area and the total absolute area on the union of
the two tails. The same bound holds simultaneously for every window. -/
structure ErrorLaw (a : ℝ) (e : ℝ → ℝ) : Prop where
  integrable : Integrable e
  signed : (∫ s, e s) = meanX
  absolute : (∫ s, |e s|) = costX
  far : ∀ {h L U : ℝ}, cutoff ≤ h → L+h ≤ a → a+h ≤ U →
    (∫ s, (Icc L U)ᶜ.indicator (fun t => |e t|) s) ≤ tail h

def rowError (a s : ℝ) := R a s - bit (s<a)
def colError (a s : ℝ) := W a s - (1-bit (s<a))

theorem rowLaw (a : ℝ) : ErrorLaw a (rowError a) := by
  have h := stepArea measX integrableX a
  have e : (fun s => |rowError a s|) = mismatch frames X a := funext (stepNorm measX a)
  refine ⟨h.1,h.2,?_,?_⟩
  · rw [e]; exact (mismatchFull measX integrableX a).2
  · intro r l u hr hl hu
    rw [e]
    exact (mismatchTail measX integrableX (cutoff0.trans hr) hl hu).trans (spillBound hr)

theorem colLaw (a : ℝ) : ErrorLaw a (colError a) := by
  let Z := fun ω => -X ω
  have hm : Measurable Z := measX.neg
  have hi : Integrable Z frames := integrableX.neg
  have h := stepArea hm hi a
  have c (s) : colError a s = -(avgStep Z a s - bit (s<a)) := by
    unfold colError W Z; ring
  have e : (fun s => |colError a s|) = mismatch frames Z a := by
    funext s; rw [c,abs_neg,stepNorm hm]
  refine ⟨?_,?_,?_,?_⟩
  · exact h.1.neg.congr (ae_of_all _ fun s => (c s).symm)
  · simp_rw [c,integral_neg,h.2]
    simp only [Z,integral_neg,neg_neg,meanX]
  · rw [e,(mismatchFull hm hi a).2]
    simp only [Z,abs_neg,costX]
  · intro r l u hr hl hu
    rw [e]
    apply (mismatchTail hm hi (cutoff0.trans hr) hl hu).trans
    simpa only [Z,spill,abs_neg,tail] using spillBound hr

theorem pairErrors (z w : V → ℂ) (x y : V) (a : ℝ)
    (hz : ‖z x-z y‖ = exp (-a)) (hw : ‖w x-w y‖ = exp a) :
    ErrorLaw a (fun s => probability z s x y - bit (s<a)) ∧
    ErrorLaw a (fun s => probability w (-s) x y - (1-bit (s<a))) := by
  simp_rw [rowEq z hz,colEq w hw]
  exact ⟨rowLaw a,colLaw a⟩

end RichCircles.Cuts.Squares
end
