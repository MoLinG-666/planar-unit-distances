module
public import PlaceDouble

/-! Construct the sites. Only the discrepancy curves and the local
graph estimates are supplied by the graph argument. All distributions,
double agreement, error functions and intervals are fixed beforehand. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Real Set Filter
open scoped Classical
variable {K E I : Type*} [Field K] [NumberField K] [Fintype E] {P : Params}

namespace Sampler
variable (B : Sampler K I E) (a : Scale P) (v : Index K)

def core : Core (B.ord v) P.τ := Classical.choice (coreExists (B.ord_one v) a.pos a.half)

def place : Place B.Path where
  law := B.paths
  subprob := B.subprob
  jump := B.jump v
  k := (rules a v).k
  L := (B.core a v).L - (rules a v).k.width
  R := (B.core a v).R + (rules a v).k.width
  ordered := by linarith only [(B.core a v).ordered,(rules a v).width0]
  cap := arch P.H v
  cap0 := (rules a v).pad0.trans (rules a v).pad_le
  tail0 := (rules a v).tail0
  bound _ := (rules a v).bound

def fail (s : ℝ) := (B.ord v).E (fun x => (rules a v).err x s)
def fraction := minority (B.ord v)

theorem edgeAverage (s : ℝ) :
    B.fail a v s = B.edges.E (fun e => (rules a v).err (B.order v e) s) :=
  B.edges.push_E _ _

theorem failureZero (v : NumberField.FinitePlace K) (s : ℝ) :
    B.fail a (.inr v) s = 0 := by
  change (B.ord (.inr v)).E (fun _ => 0) = 0
  rw [Mass.const,zero_mul]

theorem edges_formula (s : ℝ) :
    B.fraction v s = min (B.edges.E (fun i => bit (s < B.order v i)))
      (B.edges.E (fun i => bit (B.order v i ≤ s))) := by
  simp only [fraction,minority,above,cdf,ord,Mass.push_E]

theorem off {s : ℝ} (h : ¬(B.place a v).center s) : B.fraction v s < P.τ :=
  (B.core a v).outside (rules a v).width0 h

def maskedZ := (Icc (B.place a v).L (B.place a v).R).indicator (B.dual v)
def gap (g : ℝ → ℝ) := (Ico (B.place a v).L (B.place a v).R).indicator g

/-- Graph data still to be instantiated. The bounds concern the two
squared discrepancies, before restricting them to the central interval. -/
structure Observed where
  r : ℝ → ℝ
  c : ℝ → ℝ
  rm : Measurable r
  cm : Measurable c
  rb : ∀ s, 0 ≤ r s ∧ r s ≤ 4
  cb : ∀ s, 0 ≤ c s ∧ c s ≤ 4
  inside : ∀ᵐ s ∂volume, (B.place a v).center s →
    Nonempty (Inside P (B.fraction v s) (B.fail a v s) (B.dual v s)) ∧
    Nonempty (Square P ((B.place a v).row (rules a v).chart s) (r s)) ∧
    Nonempty (Square P ((B.place a v).col (rules a v).chart s) (c s))
  outside : ∀ᵐ s ∂volume, ¬(B.place a v).center s →
    Nonempty (Outside P (B.fraction v s) (B.fail a v s)
      (if s < (B.place a v).L then (B.place a v).row (rules a v).chart s
        else (B.place a v).col (rules a v).chart s))

lemma gapInt (g : ℝ → ℝ) (m : Measurable g) (h : ∀ s, 0 ≤ g s ∧ g s ≤ 4) :
    Integrable (B.gap a v g) := by
  refine ((segInt (B.place a v).L (B.place a v).R).const_mul (4:ℝ)).mono_nonneg
    (m.indicator measurableSet_Ico).aestronglyMeasurable
    (Eventually.of_forall fun _ => indicator_nonneg (fun s _ => (h s).1) _) ?_
  apply Eventually.of_forall
  intro s
  by_cases hs : s ∈ Ico (B.place a v).L (B.place a v).R
  · rw [gap,indicator_of_mem hs,segIn hs.1 hs.2.le,mul_one]; exact (h s).2
  · rw [gap,indicator_of_notMem hs]; exact mul_nonneg (by norm_num) (segPos _ _ _)

theorem maskedRange (s : ℝ) : 0 ≤ B.maskedZ a v s ∧ B.maskedZ a v s ≤ 1 := by
  by_cases hs : (B.place a v).center s
  · rw [maskedZ,indicator_of_mem (show s ∈ Icc _ _ from hs)]
    exact B.dualRange v s
  · rw [maskedZ,indicator_of_notMem (show s ∉ Icc (B.place a v).L (B.place a v).R from hs)]
    exact ⟨le_rfl,zero_le_one⟩

variable {B a v}
namespace Observed
variable (o : B.Observed a v) (hr : B.repeats ≤ P.ρ)
def site : Site P B.Path where
  p := B.place a v
  chart := (rules a v).chart
  f := B.fraction v
  Z := B.maskedZ a v
  fail := B.fail a v
  gapR := B.gap a v o.r
  gapC := B.gap a v o.c
  pad := (rules a v).pad
  pad0 := (rules a v).pad0
  f0 := minority0 _
  f1 := minorityHalf (B.ord_one v)
  i0 s := (B.ord v).nn fun x => (rules a v).nonneg x s
  z0 s := (B.maskedRange a v s).1
  z1 s := (B.maskedRange a v s).2
  r0 _ := indicator_nonneg (fun s _ => (o.rb s).1) _
  c0 _ := indicator_nonneg (fun s _ => (o.cb s).1) _
  fi := (B.core a v).integrable (B.ord_one v)
  f2i := (B.core a v).square (B.ord_one v)
  fzi := ((B.core a v).integrable (B.ord_one v)).mul_bdd (c := 1)
    ((B.dualMeas v).indicator measurableSet_Icc).aestronglyMeasurable
    (Eventually.of_forall fun s => by
      change ‖B.maskedZ a v s‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (B.maskedRange a v s).1]
      exact (B.maskedRange a v s).2)
  ii := (B.ord v).integrable _ (rules a v).int
  ri := B.gapInt a v o.r o.rm o.rb
  ci := B.gapInt a v o.c o.cm o.cb
  off s h := by
    have h1 : s ∉ Icc (B.place a v).L (B.place a v).R := h
    have h2 := mt (fun h' => Ico_subset_Icc_self h') h1
    exact ⟨indicator_of_notMem h2 _,indicator_of_notMem h2 _,indicator_of_notMem h1 _,
      (B.off a v h).le⟩
  tip := by simp [gap]
  diameter s h := by
    rw [maskedZ,indicator_of_mem (show s ∈ Icc _ _ from h),exactPad]
    exact B.dualBound hr v s
  central := by
    filter_upwards [o.inside,avoid (B.place a v).R] with s hs ne hc
    have hi : s ∈ Ico (B.place a v).L (B.place a v).R := ⟨hc.1,lt_of_le_of_ne hc.2 ne⟩
    simp only [maskedZ,indicator_of_mem (show s ∈ Icc _ _ from hc),gap,indicator_of_mem hi]
    exact hs hc
  external := o.outside
end Observed
end Sampler
end RichCircles.Cuts.Arithmetic
end
