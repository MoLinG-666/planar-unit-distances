module
public import PlaceGraph

/-! One graph sequence interface. The local graph lemmas, the two-band
sampling argument and quantitative graph input are explicitly visible. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Filter Topology Walk
open scoped Classical

/-- A stage on a sufficiently late tail of the sequence. -/
structure Stage where
  K : Type
  [field : Field K]
  [number : NumberField K]
  P : Type
  Q : Type
  [points : Fintype P]
  [centers : Fintype Q]
  [somePoint : Nonempty P]
  G : Graph P Q
  layout : Layout G K
  part : Partition Q
  par : Params
  ready : Ready G par part
  scale : Scale par
  localData : ∀ v, layout.Local part scale v

attribute [instance] Stage.field Stage.number Stage.points Stage.centers Stage.somePoint
namespace Stage
variable (m : Stage)

def input : Instance where
  K := m.K
  P := m.P
  Q := m.Q
  G := m.G
  layout := m.layout
  part := m.part
  par := m.par
  scale := m.scale
  rate := m.ready.rate
  observations v := m.layout.observed m.part m.scale v m.ready (m.localData v)

theorem windowBudget : Nonempty (Budget m.input.sys m.par.H) :=
  ⟨m.input.data.budget⟩

theorem inactive (v : NumberField.FinitePlace m.K)
    (h : v ∉ (m.layout.sampler m.part).primes) (s : ℝ) : m.input.f (.inr v) s = 0 := by
  rw [← m.input.agrees]
  exact (m.layout.sampler m.part).disappears v h s

/-- At an ordinary place the entire interval of this radius about
the lower median is in the window, even if the core is a singleton. -/
theorem band_room (v : NumberField.InfinitePlace m.K) (s : ℝ)
    (h : |s-((m.layout.sampler m.part).core m.scale (.inl v)).m| ≤ Real.log (1/m.par.τ)) :
    (m.input.sys.atV (.inl v)).p.center s := by
  let q := (m.layout.sampler m.part).core m.scale (.inl v)
  change |s-q.m| ≤ Real.log (1/m.par.τ) at h
  change q.L - Real.log (1/m.par.τ) ≤ s ∧ s ≤ q.R + Real.log (1/m.par.τ)
  rw [abs_le] at h
  constructor <;> linarith only [q.lm,q.mr,h.1,h.2]

end Stage

structure GraphSequence where
  stage : ℕ → Stage
  H : ℝ
  C : ℝ
  γ : ℝ
  positive : 0 < γ
  fixed : ∀ n, (stage n).par.H = H
  shrink : Tendsto (fun n => (stage n).par.δ + (stage n).par.ρ) atTop (𝓝 0)
  threshold : ∀ n, (stage n).par.τ = Real.sqrt ((stage n).par.δ + (stage n).par.ρ)
  small : ∀ n, (stage n).par.η =
    modulus C γ (1/(stage n).G.dQ) (2*H*(stage n).par.τ)
  bands : ∀ M : ℝ, 0 < M → ∃ k : ℝ,
    ∀ᶠ n in atTop, Nonempty (Bands (stage n).input.sys k M)

namespace GraphSequence
variable (b : GraphSequence)

theorem degreeLimit : Tendsto (fun n => 1/(b.stage n).G.dQ) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds b.shrink
  · intro n
    exact (one_div_pos.mpr (b.stage n).G.posQ).le
  · intro n
    have h : 0 ≤ ((b.stage n).part.size:ℝ)/(b.stage n).G.dP :=
      div_nonneg (Nat.cast_nonneg _) (b.stage n).G.posP.le
    linarith only [(b.stage n).ready.rate,(b.stage n).par.hd,h]

theorem tauLimit : Tendsto (fun n => (b.stage n).par.τ) atTop (𝓝 0) := by
  simp_rw [b.threshold]
  simpa only [Real.sqrt_zero] using b.shrink.sqrt

theorem etaLimit : Tendsto (fun n => (b.stage n).par.η) atTop (𝓝 0) := by
  simp_rw [b.small]
  exact modulusLimit b.positive b.degreeLimit b.tauLimit

def family : Family where
  item n := (b.stage n).input
  H := b.H
  fixed := b.fixed
  tau := b.tauLimit
  smallSets := b.etaLimit
  bands := b.bands

theorem uniform (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : Index (b.stage n).K → ℝ,
      (∀ v, ((b.stage n).input.sys.atV v).p.center (t v)) →
      (1/2)*(b.stage n).input.sys.weight.E (fun v => ((b.stage n).input.sys.atV v).gap (t v)) +
        (b.stage n).input.sys.weight.E (fun v => ((b.stage n).input.sys.atV v).p.gain (t v)) ≤
          ε*(b.stage n).input.S := b.family.uniform ε he

/-- (A) for the actual uniform incidence distribution. Inspect Stage,
Layout.Local and GraphSequence for all the residual assumptions. -/
theorem assertionA :
    Tendsto (fun n => (b.stage n).input.S) atTop atTop ∧
    Tendsto (fun n => (b.stage n).input.F / (b.stage n).input.S) atTop (𝓝 0) :=
  b.family.assertionA
end GraphSequence
end RichCircles.Cuts.Arithmetic
end
