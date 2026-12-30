module

public import RichCircles.WalkPartition

/-! The second experiment conditions the neighbours of a fixed point on
the partition class of the original centre. -/
@[expose] public section
noncomputable section
namespace RichCircles.Walk
open Finset
open scoped Classical
variable {P Q : Type*}

namespace Partition
variable (π : Partition Q) (κ : Law Q)

/-- Conditional law in a class. The fallback on a null class is immaterial. -/
def draw (a : π.Label) : Law Q :=
  if h : 0 < κ.E (π.ind a) then
    { E := fun f => π.mean κ f a
      const := by
        intro c
        rw [mean,κ.right,mul_comm,mul_div_cancel_right₀ _ h.ne']
      add := by intro f g; simp only [mean,mul_add,Law.add,add_div]
      scale := by
        intro c f
        unfold mean
        rw [← mul_div_assoc,← κ.scale]
        exact congrArg (· / κ.E (π.ind a)) (κ.congr fun _ => by ring)
      mono := by
        intro f g hfg
        exact div_le_div_of_nonneg_right
          (κ.mono fun q => mul_le_mul_of_nonneg_left (hfg q) (π.ind_nn a q)) h.le }
  else κ

lemma drawZero (f : Q → ℝ) (hf : ∀ q, |f q| ≤ 1) (u : π.Label → ℝ) :
    κ.E (fun q => u (π.tag q) * (f q - (π.draw κ (π.tag q)).E f)) = 0 := by
  let d := fun a => (π.draw κ a).E f
  have h (a : π.Label) : κ.E (fun q => π.ind a q * (f q - d (π.tag q))) = 0 := by
    have h0 := π.classZero κ f hf a
    simp only [residual,mul_sub,π.ind_pull a (π.mean κ f),π.ind_pull a d,Law.sub,Law.right] at h0 ⊢
    by_cases hp : 0 < κ.E (π.ind a)
    · simpa only [d,draw,dite_eq_left hp] using h0
    · have hz := le_antisymm (le_of_not_gt hp) (κ.nonneg (π.ind_nn a))
      rw [hz,zero_mul] at h0 ⊢
      exact h0
  let r := fun q => f q - d (π.tag q)
  calc
    _ = κ.E (fun q => ∑ a, u a * (π.ind a q * r q)) := by
      apply κ.congr
      intro q
      simp [ind,ite_mul,mul_ite,r,d]
    _ = ∑ a, κ.E (fun q => u a * (π.ind a q * r q)) :=
      κ.sum univ (fun a q => u a * (π.ind a q * r q))
    _ = 0 := by simp only [Law.scale,r,h,mul_zero,sum_const_zero]

end Partition

namespace Graph
variable [Fintype P] [Fintype Q] (G : Graph P Q)

def group (π : Partition Q) (e : P × Q) := π.draw (G.centers e.1) (π.tag e.2)

/-- The original edge witnesses positive conditional mass. -/
lemma groupEval (π : Partition Q) (x : P) (q : Q) (hx : G.edge x q) (f : Q → ℝ) :
    (G.group π (x,q)).E f = π.mean (G.centers x) f (π.tag q) := by
  have hp : 0 < (G.centers x).E (π.ind (π.tag q)) := by
    change 0 < ∑ b, G.toQ x b * π.ind (π.tag q) b
    apply lt_of_lt_of_le _ (single_le_sum (f := fun b => G.toQ x b * π.ind (π.tag q) b)
      (fun b _ => mul_nonneg (G.toQ_nn x b) (π.ind_nn _ b)) (mem_univ q))
    simp [Partition.ind,toQ,a,hx,G.dx_pos x]
  simp only [group,Partition.draw,dite_eq_left hp]

variable [Nonempty P]
def inc : Law (P × Q) where
  E f := G.μ.E fun x => (G.centers x).E fun q => f (x,q)
  const c := by simp only [Law.const]
  add f g := by simp only [Law.add]
  scale c f := by simp only [Law.scale]
  mono h := G.μ.mono fun x => (G.centers x).mono fun q => h (x,q)

lemma byCenter (f : P × Q → ℝ) :
    G.inc.E f = G.κ.E (fun q => (G.points q).E (fun x => f (x,q))) :=
  (G.transpose (fun x q => f (x,q))).symm

lemma centerZero (g : P → ℝ) (u : Q → ℝ) :
    G.inc.E (fun e => u e.2 * (g e.1 - G.m g e.2)) = 0 := by
  rw [G.byCenter]
  simp only [Law.scale,Law.sub,Law.const,m,sub_self,mul_zero]

lemma groupZero (π : Partition Q) (b : Q → ℝ) (hb : ∀ q, |b q| ≤ 1)
    (u : P → π.Label → ℝ) :
    G.inc.E (fun e => u e.1 (π.tag e.2) * (b e.2 - (G.group π e).E b)) = 0 := by
  refine Eq.trans (G.μ.congr (g := fun _ => 0) ?_) (G.μ.const 0)
  exact fun x => π.drawZero (G.centers x) b hb (u x)
end Graph
end RichCircles.Walk
end
