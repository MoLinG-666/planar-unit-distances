module
public import QNegAverage
public import QPathClip

/-! Restoration. All repetitions in the central score are retained.
On a repetition the lower comparison only needs the mass of the middle
vertex. Using that mass in the auxiliary tail average allows the weighted
degree estimate for both laws, even in singleton groups. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Restore
open Cuts Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge Walk ActualGrid Paths
open Finset MeasureTheory NumberField Disc
open scoped Classical
set_option maxHeartbeats 800000

variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
    (m : Reduction.Model G) (π : Partition Q) (X : P → ℝ) (Y : Q → ℝ) (C : P × Q → ℝ)

structure Data : Prop where
  nnX : ∀ x, 0 ≤ X x
  nnY : ∀ q, 0 ≤ Y q
  nnC : ∀ e, 0 ≤ C e
  size : G.μ.E X + G.κ.E Y ≤ 8*(m.S + τerr m π)
  linear : ∀ (x : P) (q : Q) (y : P),
    2*Y q ≤ X x + X y + 2*C (x,q) + 2*C (y,q) + 2*tails m π (.inl x) (.inr q) (.inl y)
  linear₂ : ∀ (q : Q) (x : P) (r : Q),
    2*X x ≤ Y q + Y r + 2*C (x,q) + 2*C (x,r) + 2*tails m π (.inr q) (.inl x) (.inr r)
  heights : ∀ {x q y}, G.edge x q → G.edge y q →
    2*Y q ≤ 2*ht m ((x,q),y) + (2*C (x,q)+Paths.failure m π (x,q)) +
      (2*C (y,q)+Paths.failure m π (y,q)) + 2*tails m π (.inl x) (.inr q) (.inl y)

lemma total_law {B : Type} [Fintype B] (p : Law B) (F : B → Test P Q) :
    ActualGrid.total m.layout π (fun t b => p.E (fun i => F i t b)) =
      p.E (fun i => ActualGrid.total m.layout π (F i)) := by
  change (weights m.primes).E (fun v => A m π v (fun t b => p.E (fun i => F i t b))) = _
  simp only [A_law m π _ p F]
  exact swapLaw _ _ (fun v i => A m π v (F i))

lemma total_const :
    ActualGrid.total m.layout π (fun _ _ => 1) = T m π := by
  apply Mass.cong
  intro v
  simp only [avg,Mass.const,gridOne,mul_one,window,setIntegral_const,Measure.real,
    Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr (ordered m π v)),smul_eq_mul]

def outer (x y : P ⊕ Q) : Test P Q :=
  fun t _ => bit (t.1 x = t.1 y) + bit (t.2 x = t.2 y) - 1
def W (x y : P ⊕ Q) := ActualGrid.total m.layout π (outer x y)
def W₁ (e : P × Q) := (G.points e.2).E (fun y => W m π (.inl e.1) (.inl y))
def W₂ (e : P × Q) := (G.group π e).E (fun r => W m π (.inr e.2) (.inr r))

lemma W_repeat (z : P ⊕ Q) : W m π z z = T m π := by
  have h : outer z z = fun _ _ => 1 := by funext t b; norm_num [outer,bit]
  exact (congrArg (ActualGrid.total m.layout π) h).trans (total_const m π)

lemma W_comm (x y : P ⊕ Q) : W m π x y = W m π y x := by
  unfold W
  congr 1
  funext t b
  unfold outer
  rw [eq_comm (a:=t.1 x),eq_comm (a:=t.2 x)]

lemma restore_identity (x q y : P ⊕ Q) :
    W m π x y = central m π x q y + 1/2*(W m π x q + W m π y q) := by
  have h : outer x y = fun t b => combined x q y t b + 1/2*(outer x q t b + outer y q t b) := by
    funext t b
    simp only [outer,combined,testScore,Walk.pathScore,eqScore,bit,
      eq_comm (a:=t.1 q) (b:=t.1 y),eq_comm (a:=t.2 q) (b:=t.2 y)]
    ring_nf
  unfold W
  rw [h,total_add,total_mul,total_add]
  rfl

lemma negative (F : P × Q → Test P Q) :
    G.inc.E (fun e => max 0 (-ActualGrid.total m.layout π (F e))) ≤
      ActualGrid.total m.layout π (fun t b => G.inc.E (fun e => max 0 (-F e t b))) := by
  rw [total_law m π G.inc (fun e t b => max 0 (-F e t b))]
  apply G.inc.mono
  intro e
  apply max_le
  · exact Mass.nn _ fun _ => integral_nonneg fun _ => Mass.nn _ fun _ => le_max_left _ _
  rw [←neg_one_mul,←total_mul]
  exact total_mono _ _ fun _ _ => by rw [neg_one_mul]; exact le_max_right _ _

lemma negative₁ : G.inc.E (fun e => max 0 (-W₁ m π e)) ≤ ActualGrid.total m.layout π (neg₁ G) := by
  have h (e : P × Q) : W₁ m π e = ActualGrid.total m.layout π (fun t _ => w₁ G t e.1 e.2) :=
    (total_law m π (G.points e.2) (fun y => outer (.inl e.1) (.inl y))).symm
  simp_rw [h]
  exact negative m π (fun e t _ => w₁ G t e.1 e.2)

lemma negative₂ : -ActualGrid.total m.layout π (neg₂ G π) ≤ G.inc.E (W₂ m π) := by
  have h (e : P × Q) : W₂ m π e = ActualGrid.total m.layout π (fun t _ => w₂ G π t e.1 e.2) :=
    (total_law m π (G.group π e) (fun r => outer (.inr e.2) (.inr r))).symm
  have b : G.inc.E (fun e => -(1:ℝ)*W₂ m π e) ≤ ActualGrid.total m.layout π (neg₂ G π) := by
    simp_rw [neg_one_mul,h]
    exact (G.inc.mono (fun _ => le_max_right 0 _)).trans
      (negative m π (fun e t _ => w₂ G π t e.1 e.2))
  rw [Law.scale] at b
  linarith only [b]

end RichCircles.Quant.Restore
end
