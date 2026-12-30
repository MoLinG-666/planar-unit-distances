module
public import PlaceIncidence

/-! The remaining hypotheses of (A), stated for the incidence law itself.
The field, graph and finite partition can vary with n. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open Filter Topology MeasureTheory Walk
open Real (log sqrt)
open scoped Classical

theorem Scale.of_sqrt {p : Params} (hh : 32 ≤ p.H)
    (hp : 0 < p.δ+p.ρ) (hu : p.δ+p.ρ ≤ 1/32)
    (he : p.τ = Real.sqrt (p.δ+p.ρ)) : Scale p := by
  have e : (1/(4*Real.sqrt 2))^2 = (1:ℝ)/32 := by
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  constructor
  · exact hh
  · rw [he]; exact Real.sqrt_pos.mpr hp
  · rw [he,Real.sqrt_le_iff,e]; exact ⟨by positivity,hu⟩
  · rw [he,Real.sq_sqrt hp.le]

structure Instance where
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
  scale : Scale par
  rate : 1/G.dQ+(part.size:ℝ)/G.dP ≤ par.ρ
  observations : ∀ v, (layout.sampler part).Observed scale v

attribute [instance] Instance.field Instance.number Instance.points Instance.centers Instance.somePoint
namespace Instance
variable (m : Instance)
def data := m.layout.profile m.part m.scale m.rate m.observations
def sys := m.data.system
def f (v : Index m.K) (s : ℝ) :=
  min (m.G.inc.E fun e => bit (s < -log ((md v).ab (m.layout.z e.1-m.layout.u e.2))))
      (m.G.inc.E fun e => bit (-log ((md v).ab (m.layout.z e.1-m.layout.u e.2)) ≤ s))
def S := (m.layout.sampler m.part).weight.E fun v => ∫ s, m.f v s
def F := (m.layout.sampler m.part).weight.E fun v => ∫ s, m.f v s ^ 2

theorem agrees (v : Index m.K) : (m.sys.atV v).f = m.f v :=
  funext fun s => m.layout.edgeMinority m.part v s

theorem mass : m.sys.S = m.S := by
  unfold System.S Site.S
  simp_rw [m.agrees]; rfl

theorem square : m.sys.F = m.F := by
  unfold System.F Site.F
  simp_rw [m.agrees]; rfl

theorem bounds :
    m.sys.width ≤ m.S/m.par.τ + 2*log (1/m.par.τ) ∧
    m.sys.outside ≤ 3*m.par.τ*m.par.H ∧ m.sys.edgeCost ≤ 6*m.par.τ*m.par.H := by
  rw [← m.mass]
  exact ⟨m.data.duration,m.data.costs.2⟩

theorem median :
    m.S = (m.layout.sampler m.part).weight.E (fun v => m.G.inc.E (fun e =>
      |-log ((md v).ab (m.layout.z e.1-m.layout.u e.2)) -
        ((m.layout.sampler m.part).core m.scale v).m|)) := by
  rw [← m.mass,sys,m.data.median]
  apply Mass.cong
  intro v
  rw [Layout.uniformEdge]
  apply Layout.incCongr
  intro x q h
  simp only [Sampler.order,Layout.sampler,Layout.diff,h,ite_true]
end Instance

structure Family where
  item : ℕ → Instance
  H : ℝ
  fixed : ∀ n, (item n).par.H = H
  tau : Tendsto (fun n => (item n).par.τ) atTop (𝓝 0)
  smallSets : Tendsto (fun n => (item n).par.η) atTop (𝓝 0)
  bands : ∀ M : ℝ, 0 < M → ∃ k : ℝ, ∀ᶠ n in atTop, Nonempty (Bands (item n).sys k M)

namespace Family
variable (b : Family)
def series : Series where
  V n := Index (b.item n).K
  X n := ((b.item n).layout.sampler (b.item n).part).Path
  a n := (b.item n).sys
  C := b.H
  budget n := by rw [← b.fixed n]; exact (b.item n).data.budget
  tau := b.tau
  smallSets := b.smallSets
  bands := b.bands

/-- The index is chosen before the entire vector of admissible cuts. -/
theorem uniform (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : Index (b.item n).K → ℝ,
      (∀ v, ((b.item n).sys.atV v).p.center (t v)) →
      (1/2)*(b.item n).sys.weight.E (fun v => ((b.item n).sys.atV v).gap (t v)) +
        (b.item n).sys.weight.E (fun v => ((b.item n).sys.atV v).p.gain (t v)) ≤
          ε*(b.item n).S := by
  filter_upwards [b.series.uniformLittleO ε he] with n hn t ht
  rw [← (b.item n).mass]
  exact hn t ht

/-- Conditional on the remaining graph and two-band data, for the actual
uniform-edge minority function and the normalized place weights. -/
theorem assertionA :
    Tendsto (fun n => (b.item n).S) atTop atTop ∧
    Tendsto (fun n => (b.item n).F / (b.item n).S) atTop (𝓝 0) := by
  simp_rw [← Instance.mass,← Instance.square]
  exact b.series.assertionA

end Family
end RichCircles.Cuts.Arithmetic
end
