module
public import EndMedian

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

def error (e : P × Q) := |Y M a l (.inr e.2) - M.S/2|+Z M a l e
lemma err0 (e : P × Q) : 0 ≤ error M a l e := add_nonneg (abs_nonneg _) (Z0 M a l e)

lemma meanError :
    G.inc.E (error M a l) ≤ p.H * L (Y M a l) G + 3*G.inc.E (Z M a l) + p.H := by
  let R := Y M a l
  let A := G.inc.E (both R)
  obtain ⟨t,ht⟩ := median l R
  let d := fun e : P × Q => |R (.inl e.1)-t|+|R (.inr e.2)-t|
  have g : |A-2*t| ≤ G.inc.E d := by
    have h (e) : |both R e - 2*t| ≤ d e := by
      rw [show both R e - 2*t = R (.inl e.1)-t+(R (.inr e.2)-t) by unfold both; ring]
      exact abs_add_le _ _
    have k := avgAbs (toMass G.inc) h
    rw [toMass_E,toMass_E,Law.sub,Law.const] at k
    exact k
  have b : |t-M.S/2| ≤ (G.inc.E d+2*G.inc.E (Z M a l)+p.H)/2 := by
    have z : |M.S-A| ≤ 2*G.inc.E (Z M a l)+p.H := total M a l
    rw [abs_le];constructor <;> linarith only [(abs_le.mp g).1,(abs_le.mp g).2,
      (abs_le.mp z).1,(abs_le.mp z).2]
  have e : G.inc.E (error M a l) ≤ G.inc.E (fun i => d i+|t-M.S/2|+Z M a l i) := by
    apply Law.mono;intro i
    unfold error
    apply add_le_add_left
    exact (abs_sub_le _ t _).trans (add_le_add_left (le_add_of_nonneg_left (abs_nonneg _)) _)
  rw [Law.add,Law.add,Law.const] at e
  have z : 0 ≤ G.inc.E (Z M a l) := G.inc.nonneg (Z0 M a l)
  change G.inc.E d ≤ p.H/2*L R G at ht
  have d0 : 0 ≤ G.inc.E d := G.inc.nonneg fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  change _ ≤ p.H * L R G + _ + _
  linarith only [b,e,z,ht,d0,p.hH]

def zRate (H η τ s : ℝ) := 2*H*η+2*H*τ+2*H*H*s
def rate (H z s w : ℝ) := H*(4*z+4*H*s+w*(1+2*z+H*s))+3*z+H*s
lemma coSmall (s : 0 < M.S) (f : M.F / M.S ≤ p.τ^2) :
    G.inc.E (Z M a l) ≤ zRate p.H p.η p.τ (1/M.S) * M.S := by
  apply (coTotal M a l).trans
  have t := a.pos
  have ph : 0 < p.H := by linarith only [p.hH]
  have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ s).mp f) (by positivity : 0 ≤ 2*p.H/p.τ)
  apply le_trans (add_le_add_left (add_le_add_right h _) _)
  exact le_of_eq (by unfold zRate; field_simp)

lemma estimate (s : 0 < M.S) (f : M.F / M.S ≤ p.τ^2) :
    G.inc.E (error M a l) ≤ rate p.H (zRate p.H p.η p.τ (1/M.S)) (1/M.S) (loss G)*M.S := by
  let z := zRate p.H p.η p.τ (1/M.S)
  have h : G.inc.E (Z M a l) ≤ z*M.S := coSmall M a l s f
  have w : 0 ≤ loss G := add_nonneg (div_nonneg zero_le_one G.posP.le) (div_nonneg zero_le_one G.posQ.le)
  have g : G.inc.E (both (Y M a l)) ≤ M.S+2*(z*M.S)+p.H := by
    linarith only [(abs_le.mp (total M a l)).1,h]
  have t : L (Y M a l) G ≤ 4*(z*M.S)+4*p.H+loss G*(M.S+2*(z*M.S)+p.H) := by
    linarith only [gapTotal M a l,h,mul_le_mul_of_nonneg_left g w]
  refine (meanError M a l).trans ((add_le_add_left (add_le_add
    (mul_le_mul_of_nonneg_left t (show 0 ≤ p.H by linarith only [p.hH]))
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3))) p.H).trans_eq ?_)
  change _ = rate p.H z (1/M.S) (loss G)*M.S
  unfold rate
  field_simp

end SiteData

end RichCircles.Cuts.Arithmetic.Finish
end
