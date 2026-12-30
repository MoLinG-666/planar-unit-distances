module
public import QuantActualGridMean
public import QuantNumConclusion

/-! The two central grid inequalities in Appendix A.8, including
repetitions under the first law. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.ActualGrid
open Cuts Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge Walk
open Finset MeasureTheory NumberField Disc
open scoped Classical
set_option maxHeartbeats 800000

variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P] [Field K] [NumberField K]
variable {G : Graph P Q} (l : Layout G K) (π : Partition Q)

def Z (G : Graph P Q) : Test P Q := fun t _ => firstZ G t.1 t.2
def D (G : Graph P Q) : Test P Q := fun _ b => firstD G (event b)
def I (G : Graph P Q) : Test P Q := fun t b => Edge.failure G t.1 t.2 (event b)

def phi (t : Joint (P ⊕ Q)) (x y : P) :=
  bit (t.1 (.inl x) = t.1 (.inl y)) + bit (t.2 (.inl x) = t.2 (.inl y)) - 1

def w₁ (G : Graph P Q) (t : Joint (P ⊕ Q)) (x : P) (q : Q) :=
  (G.points q).E (phi t x)

def abs₁ (G : Graph P Q) : Test P Q := fun t _ =>
  G.κ.E fun q => (G.points q).E fun x => |w₁ G t x q|

omit [Nonempty P] in
private lemma point (t : Joint (P ⊕ Q)) (Y : P × Q → Prop) (q : Q) (x y : P) :
    bothHit t.1 t.2 (.inl x) (.inl y) ≤ opp Y (x,q) (y,q) + phi t x y +
      (bit (bad t.1 t.2 Y (x,q)) + bit (bad t.1 t.2 Y (y,q))) := by
  have h : bit (t.1 (.inl x) ≠ t.1 (.inl y) ∧ t.2 (.inl x) ≠ t.2 (.inl y)) ≤
      opp Y (x,q) (y,q) + (bit (bad t.1 t.2 Y (x,q)) + bit (bad t.1 t.2 Y (y,q))) := by
    have bx := bit_nn (bad t.1 t.2 Y (x,q))
    have by' := bit_nn (bad t.1 t.2 Y (y,q))
    have bo : 0 ≤ opp Y (x,q) (y,q) := bit_nn _
    by_cases hx : bad t.1 t.2 Y (x,q)
    · rw [bit_of hx]; exact (bit_le _).trans (by linarith only [bo,by'])
    by_cases hy : bad t.1 t.2 Y (y,q)
    · rw [bit_of hy]; exact (bit_le _).trans (by linarith only [bo,bx])
    apply le_trans _ (le_add_of_nonneg_right (add_nonneg bx by'))
    apply bit_mono
    intro hn hsame
    obtain ⟨rx,cx⟩ := not_not.mp hx
    obtain ⟨ry,cy⟩ := not_not.mp hy
    by_cases hY : Y (x,q)
    · exact hn.1 ((rx.mpr hY).trans (ry.mpr (hsame.mp hY)).symm)
    exact hn.2 ((cx.mpr hY).trans (cy.mpr (mt hsame.mpr hY)).symm)
  have eq : bothHit t.1 t.2 (.inl x) (.inl y) = phi t x y +
      bit (t.1 (.inl x) ≠ t.1 (.inl y) ∧ t.2 (.inl x) ≠ t.2 (.inl y)) := by
    by_cases hr : t.1 (.inl x) = t.1 (.inl y) <;>
      by_cases hc : t.2 (.inl x) = t.2 (.inl y) <;>
      norm_num [bothHit,phi,bit,hr,hc]
  linarith only [h,eq]

theorem double_point (t : Joint (P ⊕ Q)) (b : P × Q → Bool) :
    Z G t b ≤ D G t b + abs₁ G t b + 2*I G t b := by
  unfold Z D I abs₁ firstZ firstD Edge.failure
  rw [G.byCenter, two_mul, ←Law.add, ←Law.add, ←Law.add]
  apply G.κ.mono
  intro q
  have h := (G.points q).mono fun x =>
    (G.points q).mono fun y => point t (event b) q x y
  simp only [Law.add,Law.const] at h
  refine h.trans ?_
  apply add_le_add_left
  apply add_le_add_right
  exact (G.points q).mono fun x => le_abs_self _

theorem double_agreement :
    total l π (Z G) ≤ total l π (D G) + total l π (abs₁ G) + 2*total l π (I G) := by
  have h := total_mono l π (F := Z G)
    (H := fun t b => D G t b + abs₁ G t b + 2*I G t b) double_point
  rwa [total_add,total_add,total_mul] at h

theorem grid {a c : ℝ} (m : Pick.Maximal G.edge a c gamma) (hd : 10^90 ≤ G.dQ) :
    S l π - SR l π ≤ 64 * total l π (Z G) + 49 * (total l π (D G) + total l π (I G)) := by
  rw [←total_add,←total_mul,←total_mul,←total_add]
  apply central_le
  intro v s t
  unfold Z D I
  rw [bit_event]
  apply LocalGrid.minority m hd
  · rw [(l.marginals π v s).1]
    exact min_le_left _ _
  · rw [(l.marginals π v s).2]
    exact min_le_right _ _

open MaxGraph

theorem candidate_grid {X : Pick.Input} {j : Pick.Choice X selector}
    (h : Candidate X j) (L : Layout (MaxGraph.G j) K) (π₀ : Partition j.t) :
    S L π₀ - SR L π₀ ≤ 64*total L π₀ (Z (MaxGraph.G j)) +
      49*(total L π₀ (D (MaxGraph.G j)) + total L π₀ (I (MaxGraph.G j))) :=
  grid L π₀ h.degrees.maximal h.degrees.dQ

end RichCircles.Quant.ActualGrid
end
