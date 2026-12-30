module
public import QuantTable

/-! Restoring the incident scores while retaining repeats. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant
open Cuts Walk Cuts.Arithmetic
open scoped Classical
set_option maxHeartbeats 700000

variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}

/-- Cost of restoring the central scores. The charge for the tail covers
the contribution of a repeated path to twice the majority score. -/
lemma restore_cost {S I β T ρ : ℝ} (big : 50000 < S)
    (hi : I ≤ 5*tau) (hb : β ≤ 0.39) (t : 0 ≤ T) (ti : 0 ≤ I)
    (ht : T ≤ S/tau+200) (hr : ρ ≤ 2/10^90) :
    25*tau+2*β+I+ρ*(T+16*(S+I)) ≤ S/50000 := by
  have h := mul_le_mul_of_nonneg_right hr (show 0 ≤ T+16*(S+I) by linarith)
  unfold tau at *
  linarith only [h,big,hi,hb,ht]

def starAvg (G : Graph P Q) (f : P × Q → ℝ) (e : P × Q) :=
  (G.points e.2).E (fun x => f (x,e.2))

lemma starAvg_mean (G : Graph P Q) (f : P × Q → ℝ) :
    G.inc.E (starAvg G f) = G.inc.E f := by
  rw [G.byCenter,G.byCenter f]
  simp only [starAvg,Law.const]

/-- D is the conditional mean of the tail score in the first law, with
the same probability on repeats as in the original law. The second law
enters only through its mean. -/
structure Restored (m : Reduction.Model G) (X : P → ℝ) (Y : Q → ℝ)
    (cR I N₁ N₂ : ℝ) where
  W : P × Q → ℝ
  D : P × Q → ℝ
  K : P × Q → ℝ
  C : P × Q → ℝ
  nnC : ∀ e, 0 ≤ C e
  nnK : ∀ e, 0 ≤ K e
  overlaps : G.inc.E C ≤ cR
  budget : G.inc.E K ≤ m.S/50000
  neg : G.inc.E (fun e => max 0 (-W e)) ≤ N₁
  restore : ∀ e, W e + 2*D e ≤ K e
  linear : ∀ e, 2*Y e.2 - X e.1 - (G.points e.2).E X - 2*C e - 2*starAvg G C e ≤ 2*D e
  W₂ : ℝ
  D₂ : ℝ
  neg₂ : -N₂ ≤ W₂
  restore₂ : W₂ + 2*D₂ ≤ m.S/50000
  linear₂ : 2*G.μ.E X-2*G.κ.E Y-4*cR ≤ 2*D₂
  heights : 2*G.κ.E Y ≤ 2*(first G).E (ht m) + 4*cR + 4*I + 2*G.inc.E D

variable {m : Reduction.Model G} {X : P → ℝ} {Y : Q → ℝ} {SR cR I N₁ N₂ D₁ : ℝ}

def Restored.compare (t : Restored m X Y cR I N₁ N₂)
    (c : Conclusion m.S SR cR D₁ N₁ N₂)
    (pred : |G.μ.E X+G.κ.E Y-SR| ≤ 2*(cR+I)) :
    Comparison G m.S SR cR I N₁ N₂ X Y where
  W := t.W
  R e := t.K e + 2*t.C e + 2*starAvg G t.C e
  negative := t.neg
  nn e := by
    have a : 0 ≤ starAvg G t.C e := (G.points e.2).nonneg (fun x => t.nnC (x,e.2))
    linarith only [a,t.nnC e,t.nnK e]
  rest := by
    rw [Law.add,Law.add,Law.scale,Law.scale,starAvg_mean]
    linarith only [t.budget,t.overlaps,c.overlap,c.growth]
  restore e := by unfold fluct; linarith only [t.restore e,t.linear e]
  reverse := by linarith only [t.neg₂,t.restore₂,t.linear₂,c.overlap,c.growth]
  predicted := pred

lemma Restored.lower (t : Restored m X Y cR I N₁ N₂)
    (c : Conclusion m.S SR cR D₁ N₁ N₂) :
    G.κ.E Y-2*cR-2*I-4*(m.S/50000) ≤ (first G).E (ht m) := by
  have h := G.inc.mono t.restore
  rw [Law.add,Law.scale] at h
  have n := G.inc.mono (f:=fun e => -(1:ℝ)*t.W e)
    (g:=fun e => max 0 (-t.W e))
    (fun e => by rw [neg_one_mul]; exact le_max_right _ _)
  rw [Law.scale] at n
  linarith only [t.neg,h,n,t.budget,t.heights,c.negative.1,c.growth]

end RichCircles.Quant
end
