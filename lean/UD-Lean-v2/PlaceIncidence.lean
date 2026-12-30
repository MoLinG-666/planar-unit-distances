module
public import PlaceWalk

/-! Identification with the uniform incidence law, repeated-path bound,
and the *actual* consistency errors at every place. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open Walk Finset NumberField MeasureTheory
open Real (log exp exp_neg exp_log)
open scoped Classical
variable {P Q K : Type*} [Fintype P] [Fintype Q] [Field K]
variable {G : Graph P Q}

namespace Sampler
variable {I E : Type*} [Fintype E] (B : Sampler K I E)

lemma repeatIdentity : B.repeats =
    B.joint.E (fun i => bit (B.d i.1 = B.d i.2)) := by
  have he : B.paths.total = B.joint.E (fun i => bit (B.distinct i)) := by
    change (∑ i ∈ B.joint.set.subtype B.distinct, B.joint.w i.val * 1) = _
    rw [sum_subtype_eq_sum_filter (fun i => B.joint.w i * 1), sum_filter]
    simp only [Mass.E,bit,mul_ite,mul_one,mul_zero]
  have h : B.joint.E (fun _ => 1) = 1 := (B.first _).trans B.unit
  rw [repeats,he,sub_eq_iff_eq_add,← Mass.add,← h]
  apply Mass.cong
  intro i
  by_cases ha : B.d i.1 = B.d i.2 <;> simp [distinct,bit,ha]
end Sampler

namespace Layout
variable (l : Layout G K) (π : Partition Q)
lemma sameP {x y : P} {q : Q} (h : G.edge x q) (k : G.edge y q) :
    l.diff (x,q) = l.diff (y,q) ↔ x = y := by
  simp only [diff,h,k,ite_true,sub_left_inj,l.injP.eq_iff]

lemma sameQ {x : P} {q r : Q} (h : G.edge x q) (k : G.edge x r) :
    l.diff (x,q) = l.diff (x,r) ↔ q = r := by
  simp only [diff,h,k,ite_true,sub_right_inj,l.injQ.eq_iff]

variable [Nonempty P]
theorem repeats :
    (l.sampler π).repeats ≤ 1/G.dQ + (π.size:ℝ)/G.dP := by
  let r (e : P × Q) := (G.points e.2).E (fun y => eqScore e.1 y)
  let c (e : P × Q) := (G.group π e).E (fun q => eqScore e.2 q)
  have h1 : G.inc.E r ≤ 1/G.dQ := by
    simpa only [one_mul,Law.const,mul_one] using G.firstWeighted (fun _ => 1) (fun _ => zero_le_one)
  have h2 : G.inc.E c ≤ (π.size : ℝ)/G.dP := by
    simpa only [one_mul,Law.const,mul_one] using G.secondWeighted π (fun _ => 1) (fun _ => zero_le_one)
  have he : (l.sampler π).repeats = (1/2)*(G.inc.E r+G.inc.E c) := by
    rw [Sampler.repeatIdentity,joint,experiment]
    congr 2
    · apply incCongr
      intro x q h
      apply pointsCongr
      intro y k
      change bit (l.diff (x,q) = l.diff (y,q)) = eqScore x y
      rw [l.sameP h k]; rfl
    · apply incCongr
      intro x q h
      apply groupCongr π h
      intro b k _
      change bit (l.diff (x,q) = l.diff (x,b)) = eqScore q b
      rw [l.sameQ h k]; rfl
  have hn : 0 ≤ (l.sampler π).repeats := sub_nonneg.mpr (l.sampler π).subprob
  linarith only [he,h1,h2,hn]

def Z := Sum.elim l.z l.u
def U := Sum.elim l.w l.b
variable [NumberField K] {p : Params}

theorem edgeMinority (v : Index K) (s : ℝ) :
    (l.sampler π).fraction v s =
      min (G.inc.E fun e => bit (s < -log ((md v).ab (l.z e.1-l.u e.2))))
          (G.inc.E fun e => bit (-log ((md v).ab (l.z e.1-l.u e.2)) ≤ s)) := by
  rw [Sampler.edges_formula,uniformEdge,uniformEdge]
  congr 1 <;> apply incCongr <;> intro x q h <;>
    simp only [Sampler.order,sampler,diff,h,ite_true]

theorem finiteFailure (a : Scale p) (v : FinitePlace K) :
    ∀ᵐ s ∂volume, G.inc.E (fun e => bit (¬consistent v l.Z l.U (.inl e.1) (.inr e.2) s)) =
      (l.sampler π).fail a (.inr v) s := by
  have he : ∀ᵐ s ∂volume, ∀ e : P × Q, s ≠ -log (v (l.z e.1-l.u e.2)) :=
    ae_all_iff.mpr fun _ => avoid _
  filter_upwards [he] with s hs
  rw [Sampler.failureZero,← G.inc.const 0]
  apply incCongr
  intro x q h
  have hc := (tie v l.Z l.U (.inl x) (.inr q) (l.nz x q h) (l.reciprocal x q h) s).mpr (hs (x,q))
  exact bit_not (not_not.mpr hc)

theorem ordinaryFailure (a : Scale p) (v : InfinitePlace K) (s : ℝ) :
    G.inc.E (fun e => (Squares.frames.prod Squares.frames).real
      {ω | Squares.inconsistent (v.embedding ∘ l.Z) (v.embedding ∘ l.U) (.inl e.1) (.inr e.2)
        ((l.sampler π).order (.inl v) e) s ω}) = (l.sampler π).fail a (.inl v) s := by
  rw [Sampler.edgeAverage,uniformEdge]
  apply incCongr
  intro x q h
  have pos : 0 < v (l.z x-l.u q) := v.val.pos (l.nz _ _ h)
  apply Squares.failureProb
  · change ‖v.embedding (l.z x)-v.embedding (l.u q)‖ = exp (- -log (v (l.diff (x,q))))
    rw [← map_sub,InfinitePlace.norm_embedding_eq,neg_neg]
    simp only [diff,h,ite_true,exp_log pos]
  · change ‖v.embedding (l.w x)-v.embedding (l.b q)‖ = exp (-log (v (l.diff (x,q))))
    rw [← map_sub,InfinitePlace.norm_embedding_eq,l.reciprocal x q h,exp_neg]
    simp only [diff,h,ite_true,exp_log pos]
    exact map_inv₀ v.val _

def profile (a : Scale p) (rate : 1/G.dQ + (π.size:ℝ)/G.dP ≤ p.ρ)
    (obs : ∀ v, (l.sampler π).Observed a v) : (l.sampler π).Profile p :=
  ⟨a,(l.repeats π).trans rate,obs⟩

end Layout
end RichCircles.Cuts.Arithmetic
end
