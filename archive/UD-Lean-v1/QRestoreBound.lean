module
public import QRestoreCompare
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Restore
open Cuts Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge Walk ActualGrid Paths
open Finset MeasureTheory NumberField Disc
open scoped Classical
set_option maxHeartbeats 800000

variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
    (m : Reduction.Model G) (π : Partition Q) (X : P → ℝ) (Y : Q → ℝ) (C : P × Q → ℝ)

/-- Per-endpoint cost of restoring the incident labels. -/
def bill (e : P × Q) :=
  Paths.cost m π e + β + (1/2)*Paths.failure m π e

lemma bill_nn (e : P × Q) : 0 ≤ bill m π e :=
  add_nonneg (add_nonneg (cost_nonneg _ _ _) (Moment.actual_kernel 100).1)
    (mul_nonneg (by norm_num) (mean_failure_nonneg _ _ _))

lemma bill_mean : 2*G.inc.E (bill m π) ≤ 25*tau + 2*β + τerr m π := by
  unfold bill τerr
  rw [Law.add,Law.add,Law.const,Law.scale,mean_failure]
  linarith only [mean_cost m π]

lemma restore₁ {x q y} (hx : G.edge x q) (hy : G.edge y q) :
    W m π (.inl x) (.inl y) + 2*aux₁ m π Y x q y ≤
      bill m π (x,q) + bill m π (y,q) + (T m π + 2*Y q)*eqScore x y := by
  by_cases h : x = y
  · subst y
    simp only [W_repeat,aux₁,eqScore,ite_true,mul_one]
    linarith only [bill_nn m π (x,q)]
  rw [restore_identity m π _ (.inr q)]
  simp only [aux₁,eqScore,h,ite_false,mul_zero,add_zero,bill]
  change central m π (.inl x) (.inr q) (.inl y) +
      1/2*(incident m π (x,q)+incident m π (y,q)) + _ ≤ _
  linarith only [clipP m π hx hy h,incident_le m π hx,incident_le m π hy,
    defect_nonneg m π (x,q) (y,q)]

lemma restore₂ {x q r} (hx : G.edge x q) (hr : G.edge x r) :
    W m π (.inr q) (.inr r) + 2*aux₂ m π X q x r ≤
      bill m π (x,q) + bill m π (x,r) + (T m π + 2*X x)*eqScore q r := by
  by_cases h : q = r
  · subst r
    simp only [W_repeat,aux₂,eqScore,ite_true,mul_one]
    linarith only [bill_nn m π (x,q)]
  rw [restore_identity m π _ (.inl x),W_comm m π (.inr q) (.inl x),W_comm m π (.inr r) (.inl x)]
  simp only [aux₂,eqScore,h,ite_false,mul_zero,add_zero,bill]
  change central m π (.inr q) (.inl x) (.inr r) +
      1/2*(incident m π (x,q)+incident m π (x,r)) + _ ≤ _
  linarith only [clipQ m π hx hr h,incident_le m π hx,incident_le m π hr]


def K (e : P × Q) := max 0 (W₁ m π e + 2*D₁ m π Y e)

lemma mean₁ (ny : ∀ q, 0 ≤ Y q) :
    G.inc.E (K m π Y) ≤ 2*G.inc.E (bill m π) + 1/G.dQ*(T m π + 2*G.κ.E Y) := by
  let H (q : Q) := T m π + 2*Y q
  have nn (q : Q) : 0 ≤ H q := add_nonneg (T_nonneg _ _) (mul_nonneg (by norm_num) (ny q))
  have a : G.inc.E (K m π Y) ≤ G.inc.E (fun e =>
      bill m π e + starAvg G (bill m π) e +
      H e.2*(G.points e.2).E (fun y => eqScore e.1 y)) := by
    apply Neg.inc_mono G
    intro x q hx
    apply max_le
    · exact add_nonneg (add_nonneg (bill_nn _ _ _) (Law.nonneg _ fun _ => bill_nn _ _ _))
        (mul_nonneg (nn q) (Law.nonneg _ fun _ => by unfold eqScore; split <;> norm_num))
    have b : (G.points q).E (fun y => W m π (.inl x) (.inl y) + 2*aux₁ m π Y x q y) ≤
        (G.points q).E (fun y => bill m π (x,q) + bill m π (y,q) + H q*eqScore x y) :=
      Neg.points_mono (G:=G) fun _ hy => restore₁ m π Y hx hy
    simp only [Law.add,Law.const,Law.scale] at b
    exact b
  rw [Law.add,Law.add,starAvg_mean,←two_mul] at a
  refine a.trans (add_le_add_right ?_ _)
  have h := G.firstWeighted H nn
  rwa [show G.κ.E H = T m π + 2*G.κ.E Y from by simp only [H,Law.add,Law.const,Law.scale]] at h

lemma mean₂ (nx : ∀ x, 0 ≤ X x) :
    G.inc.E (W₂ m π) + 2*G.inc.E (D₂ m π X) ≤
      2*G.inc.E (bill m π) + (π.size : ℝ)/G.dP*(T m π + 2*G.μ.E X) := by
  let H (x : P) := T m π + 2*X x
  have nn (x : P) : 0 ≤ H x := add_nonneg (T_nonneg _ _) (mul_nonneg (by norm_num) (nx x))
  have a : G.inc.E (fun e => W₂ m π e + 2*D₂ m π X e) ≤ G.inc.E (fun e =>
      bill m π e + (G.group π e).E (fun r => bill m π (e.1,r)) +
      H e.1*(G.group π e).E (fun r => eqScore e.2 r)) := by
    apply Neg.inc_mono G
    intro x q hx
    let p := G.group π (x,q)
    let f := fun r => W m π (.inr q) (.inr r) + 2*aux₂ m π X q x r
    let g := fun r => bill m π (x,q) + bill m π (x,r) + H x*eqScore q r
    have b : p.E f ≤ p.E g := by
      trans p.E (fun r => min (f r) (g r))
      · exact le_of_eq (Layout.groupCongr π hx fun r hr _ =>
          (min_eq_left (restore₂ m π X hx hr)).symm)
      exact p.mono fun _ => min_le_right _ _
    simp only [f,g,Law.add,Law.const,Law.scale] at b
    exact b
  rw [Law.add,Law.scale,Law.add,Law.add,Layout.groupAverage π G (bill m π),←two_mul] at a
  refine a.trans (add_le_add_right ?_ _)
  have h := G.secondWeighted π H nn
  rwa [show G.μ.E H = T m π + 2*G.μ.E X from by simp only [H,Law.add,Law.const,Law.scale]] at h

end RichCircles.Quant.Restore
end
