module
public import PlaceSeries

/-! The marginal law of a whole partition at one level, for either type
of place. All three vertices in a score see the same realization. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk GridPatterns NumberField Filter
open scoped Classical

variable {T : Type*}
def pureMass (x : T) : Mass T where
  set := {x}
  w _ := 1
  pos _ := zero_le_one

lemma pure_E (x : T) (f : T → ℝ) : (pureMass x).E f = f x := by
  simp [pureMass,Mass.E]

variable {V K : Type*} [Fintype V] [Field K] [NumberField K]
open Squares

def encoded (z : V → ℂ) (s : ℝ) (ω : Frame) := encode (label z s ω)

omit [Fintype V] in
lemma encodedMeas (z : V → ℂ) : Measurable (Function.uncurry (encoded z)) := by
  exact encodeMeasurable (squareMeasurable z
    (scaleMeasurable measurable_fst (measurable_fst.comp measurable_snd))
    (offsetMeas.comp (measurable_snd.comp measurable_snd)))

omit [Fintype V] in
lemma levelMeas (z : V → ℂ) (s : ℝ) : Measurable (encoded z s) :=
  encodeMeasurable (squareMeasurable z (scaleMeasurable measurable_const measurable_fst)
    (offsetMeas.comp measurable_snd))

def patterns (v : Index K) (z : V → K) (s : ℝ) : Mass (PartitionBits V) :=
  match v with
  | .inl w => (law frames (encoded (w.embedding ∘ z) s)).push Subtype.val
  | .inr w => pureMass (cell w z s)

lemma patterns_one (v : Index K) (z : V → K) (s : ℝ) : (patterns v z s).total = 1 := by
  cases v with
  | inl w => rw [patterns,Mass.push_total]; exact total frames _ (levelMeas _ _)
  | inr w => exact pure_E _ (fun _ => 1)

lemma patterns_meas (v : Index K) (z : V → K) (g : PartitionBits V → ℝ) :
    Measurable (fun s => (patterns v z s).E g) := by
  cases v with
  | inl w =>
    simp only [patterns,Mass.push_E]
    exact measurableTest frames (encodedMeas (w.embedding ∘ z)) g
  | inr w =>
    simp only [patterns,pure_E]
    exact (measurable_of_countable g).comp (cell_measurable w z)

def testScore (x q y : V) (i : PartitionBits V) := Walk.pathScore (i x) (i q) (i y)

lemma embeddedScore (v : InfinitePlace K) (z : V → K) (s : ℝ) (x q y : V) :
    (patterns (.inl v) z s).E (testScore x q y) =
      Squares.pathScore (v.embedding ∘ z) x q y s := by
  rw [patterns,Mass.push_E,expectation frames _ (levelMeas _ _)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  simp only [Set.rangeFactorization,testScore,Walk.pathScore,
    Walk.eqScore,encoded,recover]
  split_ifs <;> rfl

variable {v : Index K} {z w : V → K} {x q y : V} {j : Jump} {p : Params}

theorem Dist.average (D : Dist v z w x q y j) (a : Scale p) :
    ∀ᵐ s ∂volume,
      (rules a v).chart.R j s = (patterns v z s).E (testScore x q y) ∧
      (rules a v).chart.W j s = (patterns v w (-s)).E (testScore x q y) := by
  cases v with
  | inl v =>
    apply Eventually.of_forall
    intro s
    rw [embeddedScore,embeddedScore]
    exact ⟨(congrFun (D.embedded.rowScore _) s).symm,(congrFun (D.embedded.colScore _) s).symm⟩
  | inr v =>
    filter_upwards [D.rowScore] with s h
    rw [patterns,patterns,pure_E,pure_E]
    exact ⟨h.symm,(congrFun D.colScore s).symm⟩

end RichCircles.Cuts.Arithmetic
end
