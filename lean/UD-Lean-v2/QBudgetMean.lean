module
public import QBudgetPath

/-! Cancellation of the linear charges and the weighted repeat estimate. -/

@[expose] public section
noncomputable section
namespace RichCircles.Quant.Budget
open Cuts Walk Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge MeasureTheory Disc
open scoped Classical
set_option maxHeartbeats 1200000
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
  (m : Reduction.Model G) (π : Partition Q) 
open Paths Tail ActualGrid
set_option linter.unusedSectionVars false

lemma law_mono {f g : Tag P Q → ℝ} (h : ∀ i, active G i → f i ≤ g i) :
    (lawT G π).E f ≤ (lawT G π).E g := by
  let F := fun i => min (f i) (g i)
  have he : (lawT G π).E f = (lawT G π).E F := by
    simp only [lawT]
    congr 2
    · apply Layout.incCongr
      intro x q hx
      apply Layout.pointsCongr
      intro y hy
      exact (min_eq_left (h (.inl ((x,q),y)) ⟨hx,hy⟩)).symm
    · apply Layout.incCongr
      intro x q hx
      apply Layout.groupCongr π hx
      intro r hr _
      exact (min_eq_left (h (.inr ((x,q),r)) ⟨hx,hr⟩)).symm
  rw [he]
  exact Law.mono _ fun _ => min_le_right _ _

lemma balance (G : Graph P Q) (V : P ⊕ Q → ℝ) :
    (lawT G π).E (fun u => V (src u)) + (lawT G π).E (fun u => V (dst u)) =
      2*(lawT G π).E (fun u => V (via u)) := by
  have a : G.inc.E (fun e => (G.points e.2).E (fun y => V (.inl y))) =
      G.inc.E (fun e => V (.inl e.1)) := avP G (fun e => V (.inl e.1))
  have b : G.inc.E (fun e => (G.group π e).E (fun r => V (.inr r))) =
      G.inc.E (fun e => V (.inr e.2)) := Layout.groupAverage π G (fun e => V (.inr e.2))
  simp only [lawT,src,dst,via,Sum.elim_inl,Sum.elim_inr,Law.const,a,b]
  ring

lemma rep0 (x : P ⊕ Q) : 0 ≤ repCost m π x := by
  have t := T_nonneg m π
  have s := nonnegative_scale m
  have k := sigma_pos
  have f := farI0 m π x
  unfold repCost
  positivity

lemma mean_rep (h : High G) : 2 * (lawT G π).E (rep m π) ≤ charge m π (T m π) := by
  let V := fun q : Q => repCost m π (.inr q)
  let U := fun x : P => repCost m π (.inl x)
  let K := 3*(T m π + m.S/sigma)+16*(m.S+τerr m π)
  have hk : G.μ.E (X G (farM m π)) + G.κ.E (Y G (farM m π)) ≤ 8*(m.S+τerr m π) :=
    xy_far m π h
  have hv : G.κ.E V ≤ K := by
    change G.κ.E (fun q => 3*(T m π + m.S/sigma)+2*Y G (farM m π) q) ≤ _
    rw [Law.add,Law.const,Law.scale]
    unfold K
    linarith only [hk,G.μ.nonneg (X0 (G := G) (farM m π))]
  have hu : G.μ.E U ≤ K := by
    change G.μ.E (fun x => 3*(T m π + m.S/sigma)+2*X G (farM m π) x) ≤ _
    rw [Law.add,Law.const,Law.scale]
    unfold K
    linarith only [hk,G.κ.nonneg (Y0 (G := G) (farM m π))]
  have ha := (G.firstWeighted V (fun _ => rep0 _ _ _)).trans
    (mul_le_mul_of_nonneg_left hv (div_nonneg zero_le_one G.posQ.le))
  have hb := (G.secondWeighted π U (fun _ => rep0 _ _ _)).trans
    (mul_le_mul_of_nonneg_left hu (div_nonneg (by positivity) G.posP.le))
  simp only [lawT,rep,via,src,dst,Sum.elim_inl,Sum.elim_inr,Sum.inl.injEq,Sum.inr.injEq,Law.scale]
  rw [←mul_assoc, show (2:ℝ)*(1/2) = 1 by norm_num, one_mul,charge,add_mul]
  exact add_le_add ha hb

lemma mean_D : (lawT G π).E (D m π) = 1/2*Δ m π := by
  simp only [lawT,D,Law.const,add_zero]
  rfl

lemma mean_score (G : Graph P Q) (i : Lab P Q) :
    (lawT G π).E (fun u => test u i) = Tests.score G π i := by
  simp only [lawT,test,testScore,src,dst,via,Sum.elim_inl,Sum.elim_inr,Tests.score,Graph.paths,Law.scale,Law.add]

lemma mean_bd (G : Graph P Q) (Ω : Mass (Lab P Q)) :
    (lawT G π).E (fun u => Ω.E (test u)) = Ω.E (Tests.score G π) := by
  exact (swapLaw Ω (lawT G π) (fun i u => test u i)).symm.trans (Ω.cong (mean_score π G))

def main := ActualGrid.total m.layout π (fun t _ => Tests.score G π t.1 + Tests.score G π t.2)

lemma mean_term : (lawT G π).E (term m π) = main m π := by
  change (lawT G π).E (fun u => ActualGrid.total m.layout π (combined (src u) (via u) (dst u))) = _
  rw [←total_law m π (lawT G π) (fun u => combined (src u) (via u) (dst u))]
  unfold main
  congr 1
  funext t b
  rw [←mean_score,←mean_score,←Law.add]
  rfl

theorem aggregate (h : High G) :
    2*main m π + 4*(bdM m π).E (Tests.score G π) + Δ m π ≤
      8*G.inc.E (C G (farM m π)) + 50*tau + charge m π (T m π) := by
  have a := law_mono π (one m π h (bd_size m π h))
  simp only [Law.add,Law.scale,mean_term,mean_D,mean_bd,leftE,rightE] at a
  change _ ≤ 8*G.inc.E (farC m π) + 50*tau + charge m π (T m π)
  linarith only [a,mean_rep m π h,mean_cost m π,balance π G (farI m π)]

end RichCircles.Quant.Budget
end
