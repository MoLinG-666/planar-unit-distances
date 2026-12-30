module
public import EndMedian
@[expose] public section
noncomputable section
namespace RichCircles.Quant
open MeasureTheory Walk Finset Filter Cuts Cuts.Arithmetic GridPatterns Topology
open Cuts.Arithmetic.Finish.SiteData
open scoped Classical
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
def Binary (G : Graph P Q) := ∀ U V,
  min (Edge.mass G U V) (2-Edge.mass G U V) ≤ 8*Edge.cross G U V

lemma median8 (l : Binary G) (R : P ⊕ Q → ℝ) :
    ∃ t : ℝ, G.inc.E (fun e => |R (.inl e.1)-t|+|R (.inr e.2)-t|) ≤ 8*L R G := by
  let X := fun e : P × Q => R (.inl e.1)
  let Y := fun e : P × Q => R (.inr e.2)
  let B := equalChoice G.inc
  let U := Sum.elim X Y
  let d := (toMass B).push U
  have unit : d.total = 1 := (Mass.push_total _ _).trans (toMass_unit B)
  obtain ⟨q⟩ := coreExists (τ:=1/2) unit (by norm_num) le_rfl
  have lev (s : ℝ) : G.inc.E (fun e => cut (X e) q.m s) +
      G.inc.E (fun e => cut (Y e) q.m s) ≤ 8*G.inc.E (fun e => cut (X e) (Y e) s) := by
    let A := fun x => s < R (.inl x)
    let C := fun y => s < R (.inr y)
    have u : 2*above d s = Edge.mass G A C := by
      rw [above,show d = _ from (rfl : d = (toMass B).push U),Mass.push_E,toMass_E,Edge.mass,Law.add]
      change 2*(1/2*(_+_)) = _
      rw [←mul_assoc,show (2:ℝ)*(1/2)=1 by norm_num,one_mul];rfl
    have z : 2*minority d s = G.inc.E (fun e => cut (X e) q.m s) +
        G.inc.E (fun e => cut (Y e) q.m s) := by
      rw [q.disagreement unit]
      unfold d
      rw [Mass.push_E,toMass_E]
      simp only [Real.norm_eq_abs]
      change 2*(1/2*(_+_)) = _
      rw [←mul_assoc,show (2:ℝ)*(1/2)=1 by norm_num,one_mul];rfl
    have e : Edge.cross G A C = G.inc.E (fun i => cut (X i) (Y i) s) := by
      apply Law.congr;intro i
      change bit (¬(s<X i ↔ s<Y i)) = |bit (s<X i) - bit (s<Y i)|
      by_cases hx : s<X i <;> by_cases hy : s<Y i <;> norm_num [bit,hx,hy]
    rw [←z,←e,minority,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),u,
      show 2*cdf d s = 2-Edge.mass G A C by linarith only [complement unit s,u]]
    exact l A C
  have a := cuts G.inc X (fun _ => q.m)
  have b := cuts G.inc Y (fun _ => q.m)
  have c := cuts G.inc X Y
  have h := integral_mono (a.1.add b.1) (c.1.const_mul 8) lev
  erw [integral_add a.1 b.1,integral_const_mul,a.2,b.2,c.2] at h
  refine ⟨q.m,?_⟩
  rw [Law.add];exact h


lemma abs_mean {T : Type} (p : Law T) (f : T → ℝ) :
    |p.E f| ≤ p.E (fun i => |f i|) := by
  rw [abs_le]
  refine ⟨neg_le.mp ?_,p.mono fun i => le_abs_self (f i)⟩
  have a := p.mono (f:= fun i => (-1)*f i) (g:=fun i => |f i|)
    (fun i => by simpa only [neg_one_mul] using neg_le_abs (f i))
  rwa [p.scale,neg_one_mul] at a

lemma point_mean (G : Graph P Q) (f : P → ℝ) :
    G.inc.E (fun e => f e.1) = G.μ.E f := by
  change G.μ.E (fun x => (G.centers x).E fun _ => f x) = _
  simp only [Law.const]

lemma centre_mean (G : Graph P Q) (f : Q → ℝ) :
    G.inc.E (fun e => f e.2) = G.κ.E f := by
  rw [G.byCenter]; simp only [Law.const]

lemma point_mad (l : Binary G) (X : P → ℝ) (Y : Q → ℝ) :
    G.μ.E (fun x => |X x - G.μ.E X|) ≤ 16*G.inc.E (fun e => |X e.1 - Y e.2|) := by
  obtain ⟨m,hm⟩ := median8 l (Sum.elim X Y)
  change G.inc.E (fun e => |X e.1-m|+|Y e.2-m|) ≤ 8*G.inc.E (fun e => |X e.1-Y e.2|) at hm
  rw [Law.add,point_mean G (fun x => |X x-m|)] at hm
  have t := abs_mean G.μ (fun x => X x-m)
  rw [Law.sub,Law.const] at t
  have u := G.μ.mono (fun x => abs_sub_le (X x) m (G.μ.E X))
  rw [Law.add,Law.const,abs_sub_comm m] at u
  linarith only [hm,u,t,G.inc.nonneg (fun e => abs_nonneg (Y e.2-m))]

def fluct (G : Graph P Q) (X : P → ℝ) (Y : Q → ℝ) (e : P × Q) :=
  X e.1 + (G.points e.2).E X - 2*Y e.2

lemma fluct_mean (G : Graph P Q) (X : P → ℝ) (Y : Q → ℝ) :
    G.inc.E (fluct G X Y) = 2*(G.μ.E X-G.κ.E Y) := by
  have h := G.byCenter (fun e => X e.1)
  rw [point_mean] at h
  unfold fluct
  rw [Law.sub,Law.add,Law.scale,point_mean,centre_mean G (fun q => (G.points q).E X),
    centre_mean,←h]
  ring

lemma edge_mad (G : Graph P Q) (X : P → ℝ) (Y : Q → ℝ) :
    G.inc.E (fun e => |X e.1-Y e.2|) ≤ 1.5*G.inc.E (fun e => |fluct G X Y e|) := by
  rw [G.byCenter,G.byCenter (fun e => |fluct G X Y e|),←Law.scale]
  apply G.κ.mono
  intro q
  let p := G.points q
  have a := abs_mean p (fun x => X x+p.E X -2*Y q)
  rw [Law.sub,Law.add,Law.const,Law.const,show p.E X + p.E X -2*Y q =
    2*(p.E X-Y q) by ring,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)] at a
  have b := p.mono (f:=fun x => |X x-Y q|)
    (g:=fun x => |X x+p.E X-2*Y q| + |p.E X-Y q|) (fun x => by
      simpa only [show X x+p.E X-2*Y q-(p.E X-Y q) = X x-Y q by ring] using
        abs_sub (X x+p.E X-2*Y q) (p.E X-Y q))
  rw [Law.add,Law.const] at b
  change p.E (fun x => |X x-Y q|) ≤ 1.5*p.E (fun x => |X x+p.E X-2*Y q|)
  linarith only [a,b]

end RichCircles.Quant
end
