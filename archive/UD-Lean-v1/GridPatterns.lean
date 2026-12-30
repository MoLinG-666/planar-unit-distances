module
public import RichCircles.GridUniform

/-!
# Finite grid patterns for the k-rich unit circle proof

Add this file next to GridCheck.lean in the extracted RichCircleLean_v5
project. With the v5 dependencies available, run

    lake build RichCircles.GridUniform
    lake env lean GridPatterns.lean

The commands at the end print the logical dependencies of the main results.
This file uses Lean and Mathlib v4.37.1.

Read simultaneousSquares first. A graph, an accuracy and degree bounds
determine a partition before both systems of square labels are chosen.
For a fixed level each vertex receives one label in each plane. For the
partition argument only the sets of vertices in the same cells matter.
For example, the label of x in one plane is the function y ↦ [x and y
are in the same cell]. The theorem recover checks that equality of these
labels is precisely equality of the actual cells.

The proof works for any probability distribution on measurable angles and
offsets. Consequently it can supply the two averaged Square estimates.
To identify their scores with the arithmetic primitives one still needs
the collision law for the specific uniform rotations and translations,
the path marginal identities and the shift estimates. The file does not
assume or prove the final circle count.

Use a single distribution on the pair of equality patterns. Its support
type contains only outcomes attained by actual grids at the given level.
No independence of the two labelings or of different pairs is assumed.
-/

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.GridPatterns
open MeasureTheory Set
open scoped Classical

section FiniteLaw

variable {Ω T : Type*} [MeasurableSpace Ω] [Fintype T]
variable (μ : Measure Ω) (a : Ω → T)

/-- A finite law supported on actual outcomes. -/
def law : Mass (Set.range a) where
  set := Finset.univ
  w i := μ.real {ω | a ω = i.val}
  pos _ := measureReal_nonneg

variable [MeasurableSpace T] [MeasurableSingletonClass T]
variable [IsProbabilityMeasure μ]

/-- All real-valued tests on patterns have their original expectations. -/
theorem expectation (ha : Measurable a) (g : Set.range a → ℝ) :
    (law μ a).E g = ∫ ω, g (Set.rangeFactorization a ω) ∂μ := by
  let F (i : Set.range a) : Ω → ℝ := {ω | a ω = i.val}.indicator (fun _ => g i)
  have hm (i : Set.range a) : MeasurableSet {ω | a ω = i.val} :=
    ha (measurableSet_singleton _)
  have hf (i : Set.range a) : Integrable (F i) μ :=
    (integrable_const _).indicator (hm i)
  have he (ω : Ω) : (∑ i : Set.range a, F i ω) = g (Set.rangeFactorization a ω) := by
    rw [Finset.sum_eq_single (Set.rangeFactorization a ω)]
    · exact indicator_of_mem (show ω ∈ {v | a v = (Set.rangeFactorization a ω).val} from rfl) _
    · intro i _ h
      exact indicator_of_notMem (show ω ∉ {v | a v = i.val} from
        fun e => h (Subtype.ext (Eq.symm e))) _
    · simp
  simp_rw [← he]
  rw [integral_finsetSum _ (fun i _ => hf i)]
  unfold Mass.E law
  apply Finset.sum_congr rfl
  intro i _
  exact (integral_indicator_const (μ := μ) (g i) (hm i)).symm

theorem total (ha : Measurable a) : (law μ a).total = 1 := by
  rw [Mass.total, expectation μ a ha]
  simp

/-- The finite support may vary with the level. The expectation remains
measurable for any jointly measurable test of the level and the pattern. -/
theorem measurableAverage {A : ℝ × Ω → T} (hA : Measurable A)
    {g : ℝ × T → ℝ} (hg : Measurable g) :
    Measurable (fun s : ℝ => (law μ (fun ω => A (s,ω))).E (fun i => g (s,i.val))) := by
  have he (s : ℝ) : (law μ (fun ω => A (s,ω))).E (fun i => g (s,i.val)) =
      ∫ ω, g (s,A (s,ω)) ∂μ :=
    expectation μ _ (hA.comp (measurable_const.prodMk measurable_id)) _
  simp_rw [he]
  have h : StronglyMeasurable (Function.uncurry (fun (s : ℝ) (ω : Ω) => g (s,A (s,ω)))) :=
    (hg.comp (measurable_fst.prodMk hA)).stronglyMeasurable
  exact h.integral_prod_right.measurable

theorem measurableTest {A : ℝ × Ω → T} (hA : Measurable A) (g : T → ℝ) :
    Measurable (fun s : ℝ => (law μ (fun ω => A (s,ω))).E (fun i => g i.val)) :=
  measurableAverage μ hA (g := fun x => g x.2)
    ((measurable_of_countable g).comp measurable_snd)

end FiniteLaw

section Squares

variable {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]

/-- The label at x is the set of vertices in its cell, encoded with bits. -/
abbrev PartitionBits (V : Type*) := V → V → Bool
abbrev Joint (V : Type*) := PartitionBits V × PartitionBits V
abbrev Cell := ℤ × ℤ

def encode (c : V → Cell) : PartitionBits V := fun x y => decide (c x = c y)

omit [Fintype V] in
theorem recover (c : V → Cell) (x y : V) : encode c x = encode c y ↔ c x = c y := by
  constructor
  · intro h
    simpa [encode] using congrFun h y
  · intro h
    funext z
    simp [encode,h]

/-- The complex multiplier includes both rotation and reciprocal mesh.
The offset is expressed in units of the mesh. -/
def square (z : V → ℂ) (m u : ℂ) (x : V) : Cell :=
  (⌊(m*z x+u).re⌋,⌊(m*z x+u).im⌋)

lemma floorReal : Measurable (fun x : ℝ => ⌊x⌋) := by
  apply measurable_to_countable
  intro n
  change MeasurableSet ((Int.floor : ℝ → ℤ) ⁻¹' {⌊n⌋})
  rw [Int.preimage_floor_singleton]
  exact measurableSet_Ico

omit [Fintype V] in
theorem squareMeasurable (z : V → ℂ) {m u : Ω → ℂ} (hm : Measurable m)
    (hu : Measurable u) (x : V) : Measurable (fun ω => square z (m ω) (u ω) x) := by
  have hp : Measurable (fun ω => m ω*z x+u ω) := (hm.mul measurable_const).add hu
  exact (floorReal.comp (Complex.continuous_re.measurable.comp hp)).prodMk
    (floorReal.comp (Complex.continuous_im.measurable.comp hp))

omit [Fintype V] in
theorem encodeMeasurable {c : Ω → V → Cell} (hc : ∀ x, Measurable fun ω => c ω x) :
    Measurable (fun ω => encode (c ω)) := by
  refine Measurable.of_eval (fun x => Measurable.of_eval (fun y => ?_))
  have h : Measurable (fun ω => if c ω x = c ω y then true else false) :=
    Measurable.ite (measurableSet_eq_fun (hc x) (hc y)) measurable_const measurable_const
  simpa [encode] using h

def grids (z w : V → ℂ) (r u c v : Ω → ℂ) (ω : Ω) : Joint V :=
  (encode (square z (r ω) (u ω)), encode (square w (c ω) (v ω)))

omit [Fintype V] in
theorem gridsMeasurable (z w : V → ℂ) {r u c v : Ω → ℂ}
    (hr : Measurable r) (hu : Measurable u) (hc : Measurable c) (hv : Measurable v) :
    Measurable (grids z w r u c v) :=
  (encodeMeasurable (c := fun ω => square z (r ω) (u ω)) (squareMeasurable z hr hu)).prodMk
    (encodeMeasurable (c := fun ω => square w (c ω) (v ω)) (squareMeasurable w hc hv))


/-- Mesh 4 exp(-s) in the first coordinate and 4 exp(s) in the second.
The four parameters are two angles and two planar offsets in mesh units. -/
def scale (t θ : ℝ) : ℂ := (Real.exp t / 4 : ℝ) * Complex.exp ((θ : ℂ) * Complex.I)

lemma scaleMeasurable {t θ : Ω → ℝ} (ht : Measurable t) (hθ : Measurable θ) :
    Measurable (fun ω => scale (t ω) (θ ω)) :=
  (ht.exp.div_const 4).complex_ofReal.mul
    (Complex.continuous_exp.measurable.comp (hθ.complex_ofReal.mul_const _))

variable (z w : V → ℂ) (θ ψ : Ω → ℝ) (u v : Ω → ℂ)

def labels : ℝ × Ω → Joint V :=
  grids z w (fun p => scale p.1 (θ p.2)) (u ∘ Prod.snd)
    (fun p => scale (-p.1) (ψ p.2)) (v ∘ Prod.snd)

variable (hθ : Measurable θ) (hψ : Measurable ψ) (hu : Measurable u) (hv : Measurable v)
include hθ hψ hu hv

omit [Fintype V] in
theorem labelsMeasurable : Measurable (labels z w θ ψ u v) :=
  gridsMeasurable z w
    (scaleMeasurable measurable_fst (hθ.comp measurable_snd)) (hu.comp measurable_snd)
    (scaleMeasurable measurable_fst.neg (hψ.comp measurable_snd)) (hv.comp measurable_snd)

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- A test may inspect the two patterns together. For instance it can
choose a heaviest cell by breaking ties in a fixed order. -/
theorem levelTest (g : Joint V → ℝ) :
    Measurable (fun s : ℝ =>
      (law μ (fun ω => labels z w θ ψ u v (s,ω))).E (fun i => g i.val)) :=
  measurableTest μ (labelsMeasurable z w θ ψ u v hθ hψ hu hv) g

def both (x y : V) (a : Joint V) := bit (a.1 x = a.1 y ∧ a.2 x = a.2 y)

/-- The finite pattern law preserves the probability of agreement in both
actual grids, even for a dependent choice of rotations or translations. -/
theorem doubleAgreement (s : ℝ) (x y : V) :
    (law μ (fun ω => labels z w θ ψ u v (s,ω))).E (fun i => both x y i.val) =
    ∫ ω, bit (square z (scale s (θ ω)) (u ω) x = square z (scale s (θ ω)) (u ω) y ∧
      square w (scale (-s) (ψ ω)) (v ω) x = square w (scale (-s) (ψ ω)) (v ω) y) ∂μ := by
  have hm : Measurable (fun ω => labels z w θ ψ u v (s,ω)) :=
    (labelsMeasurable z w θ ψ u v hθ hψ hu hv).comp (measurable_const.prodMk measurable_id)
  rw [expectation μ _ hm]
  simp only [Set.rangeFactorization,both,labels,grids,Function.comp_apply,recover]

end Squares

section Walk

open RichCircles.Walk
variable {P Q Ω : Type*} [Fintype P] [Fintype Q] [Nonempty P] [MeasurableSpace Ω]
variable (G : Graph P Q) (π : Partition Q) (p : Params)
variable (good : G.Good p.δ π) (rep : 1/G.dQ+(π.size : ℝ)/G.dP ≤ p.ρ)
variable (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (A : Ω → PartitionBits (P ⊕ Q))

def distinct (i : PartitionBits (P ⊕ Q)) :=
  G.distinctScore π (fun x => i (.inl x)) (fun q => i (.inr q))

def gap (i : PartitionBits (P ⊕ Q)) :=
  G.squareGap π (fun x => i (.inl x)) (fun q => i (.inr q))

include good rep in
/-- The walk partition is fixed before taking *any* probability law on
one coordinate of the grids. The conclusion is the actual Square input. -/
theorem averagedSquare (hA : Measurable A) :
    Nonempty (Square p (∫ ω, distinct G π (A ω) ∂μ) (∫ ω, gap G π (A ω) ∂μ)) := by
  have eq (f : PartitionBits (P ⊕ Q) → ℝ) :
      (law μ A).E (fun i => f i.val) = ∫ ω, f (A ω) ∂μ :=
    expectation μ A hA (fun i => f i.val)
  rw [← eq (distinct G π), ← eq (gap G π)]
  exact ⟨Square.average (law μ A) (total μ A hA) _ _ (fun i =>
    G.squareData π (fun x => i.val (.inl x)) (fun q => i.val (.inr q)) p good rep)⟩

/-- One partition works for all random grids. The average is over the
whole grid in each realization. There is no pointwise choice of a centre. -/
theorem simultaneousRandomGrids (hd : 0 < p.δ) (hu : p.δ < 1/2)
    (hr : 1/G.dQ ≤ p.δ^4/4) :
    ∃ π : Partition Q, (π.size : ℝ) ≤ (2 : ℝ) ^ (8 / p.δ^8 * Real.log (G.K + 1)) ∧
      G.Good p.δ π ∧
      (1/G.dQ+(π.size : ℝ)/G.dP ≤ p.ρ →
      ∀ (Y : Type*) [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
        (B : Y → PartitionBits (P ⊕ Q)), Measurable B →
        Nonempty (Square p (∫ ω, distinct G π (B ω) ∂ν) (∫ ω, gap G π (B ω) ∂ν))) := by
  obtain ⟨part,hsize,hgood⟩ := G.fourEdgePartition hd hu hr
  exact ⟨part,hsize,hgood, fun hrep _ _ ν _ B hB => averagedSquare G part p hgood hrep ν B hB⟩


/-- Specialization to the two square grids in the draft, with the level,
coordinates, probability space and random parameters chosen after π.
The assumption on ρ is a sufficient bound using the partition size estimate. -/
theorem simultaneousSquares (hd : 0 < p.δ) (hu : p.δ < 1/2)
    (hr : 1/G.dQ ≤ p.δ^4/4)
    (budget : 1/G.dQ+(2 : ℝ) ^ (8 / p.δ^8 * Real.log (G.K + 1))/G.dP ≤ p.ρ) :
    ∃ π : Partition Q, (π.size : ℝ) ≤ (2 : ℝ) ^ (8 / p.δ^8 * Real.log (G.K + 1)) ∧
      G.Good p.δ π ∧
      ∀ (Y : Type*) [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
        (z w : P ⊕ Q → ℂ) (θ ψ : Y → ℝ) (u v : Y → ℂ), Measurable θ →
        Measurable ψ → Measurable u → Measurable v → ∀ s : ℝ,
        let A := fun ω => labels z w θ ψ u v (s,ω)
        Nonempty (Square p (∫ ω, distinct G π (A ω).1 ∂ν) (∫ ω, gap G π (A ω).1 ∂ν)) ∧
        Nonempty (Square p (∫ ω, distinct G π (A ω).2 ∂ν) (∫ ω, gap G π (A ω).2 ∂ν)) := by
  obtain ⟨part,hsize,hgood⟩ := G.fourEdgePartition hd hu hr
  have hrep : 1/G.dQ+(part.size : ℝ)/G.dP ≤ p.ρ :=
    (add_le_add_right (div_le_div_of_nonneg_right hsize G.posP.le) _).trans budget
  refine ⟨part,hsize,hgood,?_⟩
  intro Y _ ν _ z w θ ψ u v hθ hψ hu' hv s
  have hm : Measurable (fun ω => labels z w θ ψ u v (s,ω)) :=
    (labelsMeasurable z w θ ψ u v hθ hψ hu' hv).comp (measurable_const.prodMk measurable_id)
  exact ⟨averagedSquare G part p hgood hrep ν _ hm.fst,
    averagedSquare G part p hgood hrep ν _ hm.snd⟩

end Walk
end RichCircles.Cuts.GridPatterns
end

open RichCircles.Cuts.GridPatterns
#print axioms recover
#print axioms expectation
#print axioms total
#print axioms measurableAverage
#print axioms labelsMeasurable
#print axioms levelTest
#print axioms doubleAgreement
#print axioms averagedSquare
#print axioms simultaneousRandomGrids
#print axioms simultaneousSquares
