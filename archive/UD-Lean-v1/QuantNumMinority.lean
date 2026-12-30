module
public import QuantNumCuts

@[expose] public section
noncomputable section
namespace RichCircles.Quant
set_option maxHeartbeats 800000

open Finset Cuts Walk Cuts.Arithmetic Cuts.Arithmetic.Edge
open scoped Classical

/-! ## A.8. The single-grid estimate with no numerical premises.

For the graph of a candidate this works for every pair of coordinate
labels and every incidence bit, uniformly in the grid and threshold.
-/

namespace LocalGrid
variable {P Q T : Type} [Fintype P] [Fintype Q] [Nonempty P] [Fintype T]
variable {G : Graph P Q} {a c : ℝ} (m : Pick.Maximal G.edge a c gamma)
  (hd : 10^90 ≤ G.dQ)

include m hd in
lemma on_star (s : Star) (U : ℕ → P → Prop) (V : ℕ → Q → Prop) {f : ℝ}
    (countP : ∑ j ∈ s.labels, Pick.num (U j) ≤ (Fintype.card P:ℝ))
    (countQ : ∑ j ∈ s.labels, Pick.num (V j) ≤ (Fintype.card Q:ℝ))
    (miss : ∀ j, s.miss j = cross G (U j) (V j))
    (hit : ∀ j, s.matched j = boxMass G (U j) (V j))
    (comp : ∀ j, s.yes ≤ G.κ.E (fun q => bit (Pick.neg (V j) q)))
    (hmin : ∀ i, s.error i ≤ 1/2) (hf : f ≤ s.q.E s.rate) (hy : s.yes ≤ 1/2) :
    f ≤ 64*s.Z+49*(s.D+s.ι) := by
  have hη : 1/G.dQ ≤ 0.001 :=
    le_trans (one_div_le_one_div_of_le (by norm_num) hd) (by norm_num)
  have hh := (Labels.h_le G).trans hη
  have he := predict s hmin hf
  have hD : 0 ≤ s.D := s.q.nn fun i => (s.p i).nn fun _ => (s.p i).nn fun _ => bit_nn _
  have hZ : 0 ≤ s.Z := s.q.nn fun i => (s.p i).nn fun _ => (s.p i).nn fun _ => bit_nn _
  have hi : 0 ≤ s.ι := s.q.nn fun i => (s.p i).nn fun _ => bit_nn _
  have hy' : 0 ≤ s.yes := s.q.nn fun _ => bit_nn _
  refine grid_minority (A:=s.labels) (s:=fun j => a*Pick.num (U j)+c*Pick.num (V j))
    (p:=p s) (b:=b s) (fun j _ => (m.range _ _).1) (fun j _ => b_nonneg s j)
    ?_ ?_ hh hη hy' hy hD hi hZ he.2 ?_ ?_ ?_ (pair_count s)
  · rw [sum_add_distrib,←mul_sum,←mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left countP m.ha.le)
      (mul_le_mul_of_nonneg_left countQ m.hc.le)).trans_eq m.norm
  · linarith only [bad_count s,he.1]
  · apply Labels.matching m countQ
    have h := s.matchMass
    simp_rw [hit] at h
    linarith only [h,he.1,hy]
  · intro j _
    rw [b,add_sub_cancel,miss]
    exact Labels.cut m _ _
  · intro j _ _
    apply (Labels.complementary m (by linarith) _ _ (comp j)).trans
    apply add_le_add_left
    rw [← miss]
    have h := s.disagree j
    unfold p
    linarith only [h,he.1]

variable (r c' : P ⊕ Q → T) (Y : P × Q → Prop)
include m hd in
lemma oriented (A : Q → Prop) (f : ℝ)
    (h1 : ∀ q, (if A q then 1-rate G Y q else rate G Y q) ≤ 1/2)
    (h2 : G.κ.E (fun q => bit (A q)) ≤ 1/2)
    (h3 : f ≤ G.inc.E (fun e => bit (Y e))) :
    f ≤ 64*firstZ G r c'+49*(firstD G Y+Edge.failure G r c' Y) := by
  let S := Edge.star G r c' Y A
  let U := fun j (x : P) => code (c' (.inl x)) = j
  let V := fun j (q : Q) => ¬ A q ∧ code (c' (.inr q)) = j
  have hi : S.ι = Edge.failure G r c' Y := by
    rw [Edge.failure,G.byCenter]
    simp only [S,Edge.star,Star.ι,Star.edge,Star.fail,toMass_E,code_eq,bad,hit]
    simp only [and_comm]
  have d : S.D = firstD G Y := by simp only [S,Star.D,Edge.star,toMass_E,firstD,opp]
  have z : S.Z = firstZ G r c' := by
    simp only [S,Star.Z,Edge.star,toMass_E,firstZ,bothHit,code_eq,and_comm]
  rw [← hi,← d,← z]
  have hr (q : Q) : S.rate q = rate G Y q := by simp only [S,Star.rate,Edge.star,toMass_E,rate]
  apply on_star m hd S U V
  · exact (Labels.cells_count (fun x : P => code (c' (.inl x))) S.labels
      (fun x => mem_image_of_mem _ (mem_univ _))).le
  · apply le_trans _ (Labels.cells_count (fun q : Q => code (c' (.inr q))) S.labels
      (fun q => mem_image_of_mem _ (mem_univ _))).le
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => bitMono And.right
  · intro j
    rw [cross,G.byCenter]
    simp only [S,Star.miss,Star.edge,Edge.star,toMass_E,U,V]
  · intro j
    rw [boxMass,G.byCenter]
    simp only [S,Star.matched,Star.edge,Edge.star,toMass_E,U,V]
  · intro j
    simp only [S,Star.yes,Edge.star,toMass_E]
    exact G.κ.mono fun _ => bitMono (fun ha he => he.1 ha)
  · intro i
    rw [Star.error,hr i]
    exact h1 i
  · rw [G.byCenter] at h3
    change f ≤ (toMass G.κ).E (fun q => S.rate q)
    rw [toMass_E]
    simp_rw [hr]
    exact h3
  · simpa only [S,Star.yes,Edge.star,toMass_E] using h2

include m hd in
theorem minority (f : ℝ)
    (h1 : f ≤ G.inc.E (fun e => bit (Y e))) (h2 : f ≤ G.inc.E (fun e => bit (¬ Y e))) :
    f ≤ 64*firstZ G r c'+49*(firstD G Y+Edge.failure G r c' Y) := by
  let A (q : Q) := 1/2 < rate G Y q
  by_cases h : G.κ.E (fun q => bit (A q)) ≤ 1/2
  · refine oriented m hd r c' Y A f ?_ h h1
    intro i
    unfold A
    split <;> linarith
  let N := fun e => ¬Y e
  have hh : Edge.failure G c' r N = Edge.failure G r c' Y := by
    simp only [Edge.failure,N,bad,not_not,and_comm]
  have hD : firstD G N = firstD G Y := by simp only [firstD,N,opp,not_iff_not]
  have hz : firstZ G c' r = firstZ G r c' := by simp only [firstZ,bothHit,and_comm]
  rw [← hh,← hD,← hz]
  apply oriented m hd c' r N (fun q => ¬A q) f _ _ h2
  · intro i
    have e : rate G N i = 1-rate G Y i := by
      rw [rate,rate,eq_sub_iff_add_eq,← Law.add,← (G.points i).const 1]
      apply Law.congr
      intro x
      by_cases h : Y (x,i) <;> simp [N,bit,h]
    rw [e]
    unfold A
    split
    · linarith
    · rename_i hh; linarith only [not_not.mp hh]
  · have hsum : G.κ.E (fun q => bit (¬A q)) + G.κ.E (fun q => bit (A q)) = 1 := by
      rw [← Law.add,← G.κ.const 1]
      apply Law.congr
      intro q
      by_cases h : A q <;> simp [bit,h]
    linarith

end LocalGrid

open MaxGraph

theorem Candidate.minority {X : Pick.Input} {j : Pick.Choice X selector}
    (h : Candidate X j) {T : Type} [Fintype T] (r c : j.s ⊕ j.t → T)
    (Y : j.s × j.t → Prop) (f : ℝ)
    (h1 : f ≤ (G j).inc.E (fun e => bit (Y e)))
    (h2 : f ≤ (G j).inc.E (fun e => bit (¬ Y e))) :
    f ≤ 64*firstZ (G j) r c+49*(firstD (G j) Y+Edge.failure (G j) r c Y) :=
  LocalGrid.minority h.degrees.maximal h.degrees.dQ r c Y f h1 h2

end RichCircles.Quant
end
