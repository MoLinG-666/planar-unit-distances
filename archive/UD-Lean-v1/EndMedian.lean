module
public import EndExceptions

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic.Finish
open MeasureTheory Walk Finset Filter GridPatterns Topology
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {p : Params}
namespace SiteData
open ExpansionData
variable (M : Reduction.Model G) (a : Scale p) (v : Index M.K)

variable (l : Expansion G p)

def cut (x y s : ℝ) := |delta x y s|
lemma cuts {T : Type} [Fintype T] (m : Law T) (f g : T → ℝ) :
    Integrable (fun s => m.E (fun i => cut (f i) (g i) s)) ∧
    (∫ s,m.E (fun i => cut (f i) (g i) s)) = m.E (fun i => |f i-g i|) := by
  have h := exchange m (fun i => cut (f i) (g i)) (fun i => (stepIntegral _ _).1.abs)
  refine ⟨h.1,h.2.trans (m.congr fun i => ?_)⟩
  simpa only [cut,Real.norm_eq_abs] using absStep (f i) (g i)

lemma median (l : Expansion G p) (R : P ⊕ Q → ℝ) :
    ∃ t : ℝ, G.inc.E (fun e => |R (.inl e.1)-t|+|R (.inr e.2)-t|) ≤ (p.H/2)*L R G := by
  let X := fun e : P × Q => R (.inl e.1)
  let Y := fun e : P × Q => R (.inr e.2)
  let B := equalChoice G.inc
  let U := Sum.elim X Y
  let d := (toMass B).push U
  have unit : d.total = 1 := (Mass.push_total _ _).trans (toMass_unit B)
  obtain ⟨q⟩ := coreExists (τ:=1/2) unit (by norm_num) le_rfl
  have lev (s : ℝ) : G.inc.E (fun e => cut (X e) q.m s) +
      G.inc.E (fun e => cut (Y e) q.m s) ≤ (p.H/2)*G.inc.E (fun e => cut (X e) (Y e) s) := by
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
    exact l.binary A C
  have a := cuts G.inc X (fun _ => q.m)
  have b := cuts G.inc Y (fun _ => q.m)
  have c := cuts G.inc X Y
  have h := integral_mono (a.1.add b.1) (c.1.const_mul (p.H/2)) lev
  erw [integral_add a.1 b.1,integral_const_mul,a.2,b.2,c.2] at h
  refine ⟨q.m,?_⟩
  rw [Law.add];exact h

end SiteData

end RichCircles.Cuts.Arithmetic.Finish
end
