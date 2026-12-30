module
public import QuantPick
public import QuantMedian
public import QuantNumConclusion

@[expose] public section
noncomputable section
namespace RichCircles.Quant
open Finset Cuts Walk
open scoped Classical
set_option maxHeartbeats 800000
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable (G : Graph P Q)

abbrev Path (P Q : Type) := (P × Q) × P

/-- A uniformly chosen incidence (r,q), then an independent point x at q.
Repetitions have their actual mass. -/
def first : Law (Path P Q) where
  E f := G.inc.E fun e => (G.points e.2).E fun x => f (e,x)
  const c := by simp only [Law.const]
  add f g := by simp only [Law.add]
  scale c f := by simp only [Law.scale]
  mono a := G.inc.mono fun e => (G.points e.2).mono fun x => a (e,x)

lemma first_r (f : P → ℝ) : (first G).E (fun i => f i.1.1) = G.μ.E f := by
  change G.inc.E (fun e => (G.points e.2).E fun _ => f e.1) = _
  simp only [Law.const,point_mean]

lemma first_x (f : P → ℝ) : (first G).E (fun i => f i.2) = G.μ.E f := by
  change G.inc.E (fun e => (G.points e.2).E f) = _
  rw [←point_mean G f,G.byCenter,G.byCenter (fun e => f e.1)]
  simp only [Law.const]

def mid (X : P → ℝ) (i : Path P Q) := 1/2*(X i.1.1 + X i.2)

lemma mid_mean (X : P → ℝ) : (first G).E (mid (Q:=Q) X) = G.μ.E X := by
  unfold mid
  rw [Law.scale,Law.add,first_r,first_x];ring

lemma mid_mad (X : P → ℝ) :
    (first G).E (fun i => |mid X i - G.μ.E X|) ≤ G.μ.E (fun x => |X x-G.μ.E X|) := by
  let a (x : P) := |X x-G.μ.E X|
  have h := (first G).mono (f:=fun i => |mid X i - G.μ.E X|)
    (g:=fun i => 1/2*(a i.1.1+a i.2)) (fun i => by
      unfold mid a
      rw [abs_le]
      have l := abs_le.mp (le_refl |X i.1.1-G.μ.E X|)
      have r := abs_le.mp (le_refl |X i.2-G.μ.E X|)
      constructor <;> linarith only [l.1,l.2,r.1,r.2])
  rw [Law.scale,Law.add,first_r,first_x] at h
  change _ ≤ G.μ.E a
  linarith only [h]

/-- Integrated comparison inequalities, before using concentration. -/
structure Comparison (S SR cR I N₁ N₂ : ℝ) (X : P → ℝ) (Y : Q → ℝ) where
  W : P × Q → ℝ
  R : P × Q → ℝ
  negative : G.inc.E (fun e => max 0 (-W e)) ≤ N₁
  nn : ∀ e, 0 ≤ R e
  rest : G.inc.E R ≤ 21*(S/50000)
  restore : ∀ e, W e ≤ fluct G X Y e + R e
  reverse : -N₂ ≤ 2*(G.κ.E Y-G.μ.E X) + 21*(S/50000)
  predicted : |G.μ.E X+G.κ.E Y-SR| ≤ 2*(cR+I)

variable {G} {S SR cR I D₁ N₁ N₂ : ℝ} {X : P → ℝ} {Y : Q → ℝ}


theorem comparison_bounds (l : Binary G) (c : Conclusion S SR cR D₁ N₁ N₂)
    (b : Comparison G S SR cR I N₁ N₂ X Y) (hi : I ≤ 5*tau) :
    |G.μ.E X-G.κ.E Y| ≤ 14*(S/50000) ∧ |G.μ.E X-SR/2| ≤ 21*(S/50000) ∧
    (first G).E (fun i => |mid X i-G.μ.E X|) ≤ 1950*(S/50000) := by
  have h := G.inc.mono (f:=fun e => -(1:ℝ)*fluct G X Y e)
    (g:=fun e => max 0 (-b.W e)+b.R e)
    (fun e => by linarith only [b.restore e,le_max_right (0:ℝ) (-b.W e)])
  rw [Law.scale,Law.add,fluct_mean] at h
  have h1 := c.negative.1
  have h2 := c.negative.2
  have s := c.growth
  have h3 := b.reverse
  have ha : G.μ.E X - G.κ.E Y ≤ 13.5*(S/50000) := by linarith only [h3,h2]
  have hb : -(13.5*(S/50000)) ≤ G.μ.E X-G.κ.E Y := by
    linarith only [h,h1,b.negative,b.rest]
  have g := G.inc.mono (f:=fun e => |fluct G X Y e|)
    (g:=fun e => fluct G X Y e + 2*(max 0 (-b.W e)+b.R e))
    (fun e => by
      rw [abs_le]
      constructor <;> linarith only [b.restore e,le_max_right (0:ℝ) (-b.W e),
        le_max_left (0:ℝ) (-b.W e),b.nn e])
  rw [Law.add,Law.scale,Law.add,fluct_mean] at g
  have hz : G.inc.E (fun e => |fluct G X Y e|) ≤ 81*(S/50000) := by
    linarith only [g,b.rest,h1,b.negative,ha]
  refine ⟨abs_le.mpr ⟨by linarith only [hb,s],by linarith only [ha,s]⟩,?_,?_⟩
  · have v := abs_le.mp b.predicted
    unfold tau at hi
    rw [abs_le]
    constructor <;> linarith only [ha,hb,c.overlap,hi,v.1,v.2,s]
  · exact (mid_mad G X).trans (by linarith only [point_mad l X Y,edge_mad G X Y,hz,s])


def usable (S : ℝ) (h e : Path P Q → ℝ) (x : P) (q : Q) (r : P) :=
  S/4 ≤ h ((r,q),x) ∧ e ((r,q),x) ≤ 0.0027*S

theorem usable_probability (l : Binary G) (c : Conclusion S SR cR D₁ N₁ N₂)
    (b : Comparison G S SR cR I N₁ N₂ X Y) (hi : I ≤ 5*tau)
    (h e : Path P Q → ℝ)
    (nn : ∀ i, 0 ≤ e i)
    (pred : (first G).E e ≤ D₁+4*(cR+I))
    (upper : ∀ i, 2*h i ≤ 2*mid X i+e i)
    (lower : G.κ.E Y-2*cR-2*I-4*(S/50000) ≤ (first G).E h) :
    0.2 ≤ G.μ.E (success G (usable S h e)) := by
  obtain ⟨m,w,t⟩ := comparison_bounds l c b hi
  unfold tau at hi
  have big := c.growth
  have he : (first G).E e ≤ 83*(S/50000) := by
    linarith only [pred,c.turns,c.overlap,hi,big]
  have ma := (first G).mono (f:=fun i => |h i-mid X i|)
    (g:=fun i => e i+mid X i-h i) (fun i => by
      rw [abs_le]
      constructor <;> linarith only [nn i,upper i])
  rw [Law.sub,Law.add,mid_mean] at ma
  have me : (first G).E (fun i => |h i-mid X i|) ≤ 111*(S/50000) := by
    linarith only [ma,lower,c.overlap,hi,big,(abs_le.mp m).2,he]
  have mh := (first G).mono (fun i =>
    (abs_sub_le (h i) (mid X i) (SR/2)).trans
      (add_le_add_right (abs_sub_le (mid X i) (G.μ.E X) (SR/2)) _))
  rw [Law.add,Law.add,Law.const] at mh
  have mh' : (first G).E (fun i => |h i-SR/2|) ≤ 2082*(S/50000) := by
    linarith only [mh,t,w,me]
  let f (i : Path P Q) := bit (usable S h e i.2 i.1.2 i.1.1)
  have mk := (first G).mono (f:=fun i => 16000*(S/50000)*(1-f i))
    (g:=fun i => 120*e i + |h i-SR/2| + (SR/2-h i)) (fun i => by
      by_cases good : S/4 ≤ h i ∧ e i ≤ 0.0027*S
      · have hf : f i = 1 := bit_of good
        rw [hf,sub_self,mul_zero]
        linarith only [nn i, le_abs_self (h i-SR/2)]
      · have hf : f i = 0 := bit_not good
        rw [hf]
        by_cases z : S/4 ≤ h i
        · have a := lt_of_not_ge (fun a => good ⟨z,a⟩)
          linarith only [a,big,le_abs_self (h i-SR/2)]
        · linarith only [lt_of_not_ge z,c.most,nn i,neg_le_abs (h i-SR/2)])
  rw [Law.scale,Law.sub,Law.const,Law.add,Law.add,Law.scale,Law.sub,Law.const] at mk
  change 0.2 ≤ (first G).E f
  apply le_of_mul_le_mul_left _ (show 0 < S by linarith)
  linarith only [mk,he,mh',big,lower,c.overlap,hi,(abs_le.mp w).1,(abs_le.mp m).2]

end RichCircles.Quant
end
