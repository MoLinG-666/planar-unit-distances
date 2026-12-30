module
public import ActualSelect

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk Finset Filter GridPatterns
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {π : Partition Q} {p : Params}


open NumberField
def infLaw (K : Type) [Field K] [NumberField K] : Mass (InfinitePlace K) where
  set := univ
  w := fun v => (v.mult : ℝ)/degree K
  pos _ := div_nonneg (Nat.cast_nonneg _) (degree_pos K).le

section
variable [Field K] [NumberField K] (S : Finset (FinitePlace K))
lemma inf_eq (f : InfinitePlace K → ℝ) :
    (infLaw K).E f = (weights S).E (Sum.elim f (fun _ => 0)) := by
  rw [average]
  simp only [infLaw,Mass.E,Sum.elim_inl,Sum.elim_inr,sum_const_zero,add_zero,sum_div,div_mul_eq_mul_div]

lemma infUnit : (infLaw K).total = 1 := by
  rw [Mass.total,inf_eq ∅]
  exact (Mass.cong _ (g := arch 1) (by rintro (v|v) <;> rfl)).trans (archAverage ∅ 1)

lemma inf_le (f : Index K → ℝ) (h : ∀ v, 0 ≤ f v) :
    (infLaw K).E (fun v => f (.inl v)) ≤ (weights S).E f := by
  rw [inf_eq S]
  apply Mass.mono
  rintro (v|v)
  · exact le_rfl
  · exact h _
end

namespace Stage
open Layout
theorem bands (m : Stage) {M : ℝ} (hm : 0 < M) (hp : room M ≤ Real.log (1/m.par.τ)) :
    Nonempty (Bands m.input.sys (Mesh.count (diameterCap M)) M) := by
  choose r c d h using fun v => m.chooseBands v hm hp
  let B := m.layout.sampler m.part
  refine ⟨⟨InfinitePlace m.K × Inc m.G,Edge.parallel (infLaw m.K) (incMass m.G),?_,
    fun i => ChartsAt.band m.part (d i.1) i.2,?_,?_⟩⟩
  · rw [Mass.total,Edge.parE]
    change (infLaw m.K).E (fun _ => (incMass m.G).total) = 1
    rw [incUnit,Mass.const,infUnit,mul_one]
  · rw [Edge.parE,m.input.mass,m.input.median]
    refine le_trans ?_ (inf_le B.primes (fun v => m.G.inc.E (fun e =>
      |-Real.log ((md v).ab (m.layout.z e.1-m.layout.u e.2)) -
        (B.core m.scale v).m|)) (fun _ => m.G.inc.nonneg fun _ => abs_nonneg _))
    exact le_of_eq ((infLaw m.K).cong fun v => ChartsAt.mean m.part (d v))
  · rw [Edge.parE]
    refine le_trans ?_ (show m.input.sys.energy ≤ 2*m.input.sys.energy by
      linarith only [m.input.sys.energy0])
    refine le_trans ?_ (inf_le B.primes (fun v => (m.input.sys.atV v).energy)
      (fun v => add_nonneg (integral_nonneg (m.input.sys.atV v).r0)
        (integral_nonneg (m.input.sys.atV v).c0)))
    exact (infLaw m.K).mono fun v => (ChartsAt.meanCost m.part (d v)).trans_le (h v)
end Stage

end RichCircles.Cuts.Arithmetic
end
