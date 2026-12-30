module
public import QRestoreScore
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Restore
open Cuts Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge Walk ActualGrid Paths
open Finset MeasureTheory NumberField Disc
open scoped Classical
set_option maxHeartbeats 800000

variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
    (m : Reduction.Model G) (π : Partition Q) (X : P → ℝ) (Y : Q → ℝ) (C : P × Q → ℝ)

def aux₁ (x : P) (q : Q) (y : P) :=
  if x = y then Y q else tails m π (.inl x) (.inr q) (.inl y)
def aux₂ (q : Q) (x : P) (r : Q) :=
  if q = r then X x else tails m π (.inr q) (.inl x) (.inr r)
def D₁ (e : P × Q) := (G.points e.2).E (aux₁ m π Y e.1 e.2)
def D₂ (e : P × Q) := (G.group π e).E (aux₂ m π X e.2 e.1)

lemma linear (a : Data m π X Y C) (e : P × Q) :
    2*Y e.2 - X e.1 - (G.points e.2).E X - 2*C e - 2*starAvg G C e ≤ 2*D₁ m π Y e := by
  rcases e with ⟨x,q⟩
  have b (y : P) : 2*Y q ≤
      X x + X y + 2*C (x,q) + 2*C (y,q) + 2*aux₁ m π Y x q y := by
    unfold aux₁; split
    · linarith only [a.nnX x,a.nnX y,a.nnC (x,q),a.nnC (y,q)]
    exact a.linear x q y
  have t := (G.points q).mono b
  simp only [Law.add,Law.const,Law.scale] at t
  simp only [D₁,starAvg]
  linarith only [t]

lemma linear₂ (a : Data m π X Y C) :
    2*G.μ.E X - 2*G.κ.E Y - 4*G.inc.E C ≤ 2*G.inc.E (D₂ m π X) := by
  have b (e : P × Q) : 2*X e.1 ≤ Y e.2 + (G.group π e).E Y + 2*C e +
      2*(G.group π e).E (fun r => C (e.1,r)) + 2*D₂ m π X e := by
    rcases e with ⟨x,q⟩
    have u (r : Q) : 2*X x ≤
        Y q + Y r + 2*C (x,q) + 2*C (x,r) + 2*aux₂ m π X q x r := by
      unfold aux₂; split
      · linarith only [a.nnY q,a.nnY r,a.nnC (x,q),a.nnC (x,r)]
      exact a.linear₂ q x r
    have t := (G.group π (x,q)).mono u
    simp only [Law.add,Law.const,Law.scale] at t
    exact t
  have t := G.inc.mono b
  rw [Law.scale,Law.add,Law.add,Law.add,Law.add,Law.scale,Law.scale,Law.scale,
    Layout.groupAverage π G C] at t
  have u : G.inc.E (fun e => (G.group π e).E Y) = G.κ.E Y :=
    (Layout.groupAverage π G (fun e => Y e.2)).trans (centre_mean G Y)
  rw [u,point_mean,centre_mean] at t
  linarith only [t]

lemma ht_nn (i : Path P Q) : 0 ≤ 2*ht m i := by
  have a := Finish.SiteData.valAbs m (r:=rot m i) (Finish.SiteData.ratio0 m _ _)
    (Finish.SiteData.cover m _ _)
  unfold ht
  rw [←a]
  exact Mass.nn _ fun _ => abs_nonneg _

lemma heights (a : Data m π X Y C) :
    2*G.κ.E Y ≤ 2*(first G).E (ht m) + 4*G.inc.E C + 4*τerr m π + 2*G.inc.E (D₁ m π Y) := by
  let f := Paths.failure m π
  let h (e : P × Q) := (G.points e.2).E fun y => ht m (e,y)
  have b : G.inc.E (fun e => 2*Y e.2) ≤ G.inc.E (fun e =>
      2*h e + (2*C e+f e) + (2*starAvg G C e+starAvg G f e) + 2*D₁ m π Y e) := by
    apply Neg.inc_mono G
    intro x q hx
    have u : (G.points q).E (fun _ => 2*Y q) ≤ (G.points q).E (fun y =>
        2*ht m ((x,q),y) + (2*C (x,q)+f (x,q)) + (2*C (y,q)+f (y,q)) +
        2*aux₁ m π Y x q y) := by
      apply Neg.points_mono
      intro y hy
      unfold aux₁; split
      · unfold f
        linarith only [ht_nn m ((x,q),y),a.nnC (x,q),a.nnC (y,q),
          mean_failure_nonneg m π (x,q),mean_failure_nonneg m π (y,q)]
      exact a.heights hx hy
    simp only [Law.add,Law.const,Law.scale] at u
    exact u
  rw [Law.scale,centre_mean,Law.add,Law.add,Law.add,Law.scale,Law.add,Law.add,
    Law.scale,Law.scale,Law.scale,starAvg_mean,starAvg_mean] at b
  have n : 0 ≤ G.inc.E f := G.inc.nonneg (mean_failure_nonneg _ _)
  have v : G.inc.E f = τerr m π := mean_failure _ _
  have hh : G.inc.E h = (first G).E (ht m) := rfl
  linarith only [n,v,hh,b]

end RichCircles.Quant.Restore
end
