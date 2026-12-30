module
public import PlaceScore

/-! Use the walk partition for every pattern at every place.
Only the marking and tail witnesses remain local inputs. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk GridPatterns
open scoped Classical

variable {P Q K : Type*} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {π : Partition Q} {p : Params}

structure Ready (G : Graph P Q) (p : Params) (π : Partition Q) : Prop where
  good : G.Good p.δ π
  rate : 1/G.dQ+(π.size:ℝ)/G.dP ≤ p.ρ

theorem partitionReady (G : Graph P Q) (p : Params)
    (hd : 0 < p.δ) (hu : p.δ < 1/2) (hr : 1/G.dQ ≤ p.δ^4/4)
    (hc : 1/G.dQ+(2:ℝ)^(G.exponent p.δ)/G.dP ≤ p.ρ) :
    ∃ π, Ready G p π := by
  obtain ⟨t,hs,hg⟩ := G.fourEdgePartition hd hu hr
  exact ⟨t,hg,(add_le_add_right (div_le_div_of_nonneg_right hs G.posP.le) _).trans hc⟩

namespace Ready
variable (r : Ready G p π)

include r in
theorem gapRange (a : Scale p) (i : PartitionBits (P ⊕ Q)) :
    0 ≤ gap G π i ∧ gap G π i ≤ 4 := by
  let f := fun x => i (.inl x)
  let b := fun q => i (.inr q)
  have h : G.paths π f b Walk.pathScore ≤ 1 := by
    apply G.inc.le
    intro e
    have h1 := (G.points e.2).le fun y => scoreUpper (f e.1) (b e.2) (f y)
    have h2 := (G.group π e).le fun q => scoreUpper (b e.2) (f e.1) (b q)
    linarith only [h1,h2]
  have hd : p.δ ≤ 1/4 := by nlinarith only [a.rate,p.hr,a.half,p.ht]
  change 0 ≤ G.squareGap π f b ∧ G.squareGap π f b ≤ 4
  exact ⟨G.inc.nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    by linarith only [hd,h,(abs_le.mp (G.gridEstimate π f b r.good)).1]⟩

include r in
theorem meanRange (a : Scale p) (m : Mass (PartitionBits (P ⊕ Q))) (h : m.total = 1) :
    0 ≤ m.E (gap G π) ∧ m.E (gap G π) ≤ 4 := by
  refine ⟨m.nn (fun i => (r.gapRange a i).1),?_⟩
  exact (m.mono (g := fun _ => 4) (fun i => (r.gapRange a i).2)).trans_eq
    (by rw [m.const,h,mul_one])

include r in
def squareMean (m : Mass (PartitionBits (P ⊕ Q))) (h : m.total = 1) :
    Square p (m.E (GridPatterns.distinct G π)) (m.E (gap G π)) :=
  Square.average m h _ _ fun i =>
    G.squareData π (fun x => i (.inl x)) (fun q => i (.inr q)) p r.good r.rate
end Ready

variable [Field K] [NumberField K]

namespace Layout
variable (l : Layout G K) (π : Partition Q) (a : Scale p) (v : Index K)
def rowGap (s : ℝ) := (patterns v l.Z s).E (gap G π)
def colGap (s : ℝ) := (patterns v l.U (-s)).E (gap G π)

/-- These two graph witnesses are the outstanding per-level input.
There are no square, product-formula, marginal or quantile hypotheses. -/
structure Local : Prop where
  marking : ∀ᵐ s ∂volume, ((l.sampler π).place a v).center s →
    Nonempty (Inside p ((l.sampler π).fraction v s) ((l.sampler π).fail a v s)
      ((l.sampler π).dual v s))
  tails : ∀ᵐ s ∂volume, ¬((l.sampler π).place a v).center s →
    Nonempty (Outside p ((l.sampler π).fraction v s) ((l.sampler π).fail a v s)
      (if s < ((l.sampler π).place a v).L then ((l.sampler π).place a v).row (rules a v).chart s
        else ((l.sampler π).place a v).col (rules a v).chart s))

theorem squares (r : Ready G p π) :
    ∀ᵐ s ∂volume,
    Nonempty (Square p (((l.sampler π).place a v).row (rules a v).chart s) (l.rowGap π v s)) ∧
    Nonempty (Square p (((l.sampler π).place a v).col (rules a v).chart s) (l.colGap π v s)) := by
  filter_upwards [l.agreement π v a] with s hs
  rw [hs.1,hs.2]
  exact ⟨⟨r.squareMean _ (patterns_one _ _ _)⟩,⟨r.squareMean _ (patterns_one _ _ _)⟩⟩

def observed (r : Ready G p π) (h : l.Local π a v) : (l.sampler π).Observed a v where
  r := l.rowGap π v
  c := l.colGap π v
  rm := patterns_meas _ _ _
  cm := (patterns_meas v l.U (gap G π)).comp measurable_id.neg
  rb s := r.meanRange a _ (patterns_one _ _ _)
  cb s := r.meanRange a _ (patterns_one _ _ _)
  inside := by
    filter_upwards [h.marking,l.squares π a v r] with s hm hs hc
    exact ⟨hm hc,hs⟩
  outside := h.tails

def assemble (r : Ready G p π) (h : ∀ v, l.Local π a v) : (l.sampler π).Profile p :=
  l.profile π a r.rate (fun v => l.observed π a v r (h v))

end Layout
end RichCircles.Cuts.Arithmetic
end
