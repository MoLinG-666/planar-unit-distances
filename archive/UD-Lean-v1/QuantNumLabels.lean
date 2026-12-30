module
public import QuantNumInput

@[expose] public section
noncomputable section
namespace RichCircles.Quant
set_option maxHeartbeats 800000

open Finset Cuts Walk Cuts.Arithmetic Cuts.Arithmetic.Edge
open scoped Classical

/-! ## A.1. Rectangles and the agreement estimate

The label set may be infinite. Only labels actually used by a point
or a centre enter the sums below. In particular the estimate is
independent of both the alphabet and the grid.
-/

namespace Labels

variable {P Q T : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {a c : ℝ}

def h (G : Graph P Q) := (Fintype.card Q:ℝ) / G.edges

lemma h_le (G : Graph P Q) : h G ≤ 1/G.dQ := by
  have e := Pick.costQ G Pick.full
  rw [Pick.numFull, show (fun q : Q => bit (Pick.full q)) = fun _ => 1
    by ext; simp [bit,Pick.full],Law.const,mul_one] at e
  exact e

lemma ratio (G : Graph P Q) : Pick.excess G.edge / G.edges = 1-h G := by
  rw [Pick.excess,Pick.totalG,sub_div,div_self G.edge_pos.ne']; rfl

variable (m : Pick.Maximal G.edge a c gamma)
include m in
lemma rectangle (U : P → Prop) (V : Q → Prop) :
    boxMass G U V ≤ (1-h G)*(a*Pick.num U+c*Pick.num V)^(1+gamma)+Pick.num V/G.edges ∧
    (1-h G)*(a*Pick.num U+c*Pick.num V) ≤ mass G U V := by
  have u := div_le_div_of_nonneg_right (m.bound U V) G.edge_pos.le
  rw [sub_div,Pick.volG,←div_mul_eq_mul_div,ratio] at u
  have v := m.deleted U V
  rw [ratio] at v
  exact ⟨sub_le_iff_le_add.mp u,
    v.trans (sub_le_self _ (G.inc.nonneg fun _ => bit_nn _))⟩

include m in
lemma joint (hd : 10^90 ≤ G.dQ) (U : P → Prop) (V : Q → Prop) :
    boxMass G U V ≤ 1.01*(mass G U V)^(1+gamma)+(1/G.dQ)*mass G U V := by
  have hl := (rectangle m U V).2
  have ht := (h_le G).trans (one_div_le_one_div_of_le (by norm_num) hd)
  have hs := (m.range U V).1
  have hz := Pick.mpos G U V
  have hb : a*Pick.num U+c*Pick.num V ≤ 1.01*mass G U V := by
    linarith only [hl,hs,mul_le_mul_of_nonneg_right ht hs]
  apply (m.high U V hb).trans
  apply add_le_add_left
  rw [Real.mul_rpow (by norm_num) hz, Real.rpow_add_of_nonneg hz zero_le_one gamma_pos.le,
      Real.rpow_one]
  have hp : (1.01:ℝ)^gamma ≤ 1.01 := Real.rpow_le_self_of_one_le
    (by norm_num) (by norm_num [gamma])
  have nn : 0 ≤ boxMass G U V := G.inc.nonneg fun _ => bit_nn _
  calc
    _ ≤ mass G U V*(1.01*(mass G U V)^gamma) := by
      exact mul_le_mul (sub_le_self _ nn)
        (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hz _)) (by positivity) hz
    _ = _ := by ring

def disagree (G : Graph P Q) (f : P → T) (g : Q → T) :=
  G.inc.E fun e => bit (f e.1 ≠ g e.2)

def used (f : P → T) (g : Q → T) := univ.image f ∪ univ.image g
def cell {R : Type} (f : R → T) (i : T) : R → Prop := fun x => f x = i
def weight (a c : ℝ) (f : P → T) (g : Q → T) (i : T) :=
  a*Pick.num (cell f i)+c*Pick.num (cell g i)
def outside (G : Graph P Q) (f : P → T) (g : Q → T) (i : T) :=
  mass G (Pick.neg (cell f i)) (Pick.neg (cell g i))

lemma used_nonempty (f : P → T) (g : Q → T) : (used f g).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty P›
  exact ⟨f x,mem_union_left _ (mem_image_of_mem _ (mem_univ _))⟩

lemma cells_count {R : Type} [Fintype R] (f : R → T) (s : Finset T)
    (hs : ∀ x, f x ∈ s) :
    ∑ i ∈ s, Pick.num (cell f i) = (Fintype.card R:ℝ) := by
  unfold Pick.num
  rw [sum_comm]
  have one (x : R) : ∑ i ∈ s, bit (cell f i x) = 1 := by
    rw [sum_eq_single_of_mem (f x) (hs x)]
    · exact bit_of rfl
    · exact fun i _ hi => bit_not (fun u => hi (Eq.symm u))
  simp [one]

omit [Nonempty P] in
include m in
lemma weight_sum (f : P → T) (g : Q → T) :
    ∑ i ∈ used f g, weight a c f g i = 1 := by
  simp only [weight,sum_add_distrib,←mul_sum]
  rw [cells_count f (used f g) (fun x => mem_union_left _ (mem_image_of_mem _ (mem_univ _))),
    cells_count g (used f g) (fun q => mem_union_right _ (mem_image_of_mem _ (mem_univ _)))]
  exact m.norm

lemma match_sum (G : Graph P Q) (f : P → T) (g : Q → T) :
    ∑ i ∈ used f g, boxMass G (cell f i) (cell g i) = 1-disagree G f g := by
  unfold boxMass disagree
  rw [← G.inc.sum (used f g) (fun i e => bit (cell f i e.1 ∧ cell g i e.2)),
    ← G.inc.const 1,← Law.sub]
  apply G.inc.congr
  intro e
  have hmem : f e.1 ∈ used f g := mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  rw [sum_eq_single_of_mem (f e.1) hmem]
  · by_cases h : f e.1 = g e.2
    · simp [cell,bit,h]
    · simp [cell,bit,h,Ne.symm h]
  · intro i _ hi
    exact bit_not (fun u => hi u.1.symm)


include m in
lemma largest_sum (f : P → T) (g : Q → T) (w : T)
    (big : ∀ i ∈ used f g, weight a c f g i ≤ weight a c f g w) :
    1-disagree G f g ≤ (1-h G)*(weight a c f g w)^gamma + h G := by
  have hp : 0 ≤ 1-h G := (ratio G) ▸ (div_nonneg m.hl.le G.edge_pos.le)
  have hi (i : T) (hi : i ∈ used f g) :
      boxMass G (cell f i) (cell g i) ≤
      (1-h G)*(weight a c f g w)^gamma*weight a c f g i + Pick.num (cell g i)/G.edges := by
    apply (rectangle m (cell f i) (cell g i)).1.trans
    have hx : 0 ≤ weight a c f g i := (m.range _ _).1
    apply add_le_add_left
    change (1-h G)*(weight a c f g i)^(1+gamma) ≤ _
    rw [Real.rpow_add_of_nonneg hx zero_le_one gamma_pos.le,Real.rpow_one,mul_assoc,
      mul_comm ((weight a c f g w)^gamma)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx (big i hi) gamma_pos.le) hx) hp
  have hh := sum_le_sum hi
  rw [match_sum,sum_add_distrib,←mul_sum,weight_sum m,mul_one,←sum_div,
    cells_count g (used f g) (fun q => mem_union_right _ (mem_image_of_mem _ (mem_univ _)))] at hh
  exact hh

include m in
lemma outside_bound (f : P → T) (g : Q → T) (i : T) :
    outside G f g i ≤ disagree G f g + 2*(1-weight a c f g i) +
      2*(1/G.dQ)*outside G f g i := by
  let U := Pick.neg (cell f i)
  let V := Pick.neg (cell g i)
  have hc : cross G U V ≤ disagree G f g := by
    apply G.inc.mono
    intro e
    apply bitMono
    intro n t
    exact n (by simp [U,V,Pick.neg,cell,t])
  rw [crossEq] at hc
  have hm : a*Pick.num U+c*Pick.num V = 1-weight a c f g i := by
    unfold U V weight
    rw [Pick.numNeg,Pick.numNeg]
    linarith only [m.norm]
  have hb := div_le_div_of_nonneg_right (m.linear U V) G.edge_pos.le
  rw [sub_div,Pick.volG,←div_mul_eq_mul_div,ratio] at hb
  have h₁ : 0 ≤ h G := by unfold h; have := G.edge_pos; positivity
  have h₂ := Pick.costQ G V
  have h₃ := mul_nonneg (one_div_pos.mpr G.posQ).le (G.μ.nonneg (fun x => bit_nn (U x)))
  change mass G U V ≤ _ + _ * mass G U V
  have h₄ := mul_nonneg h₁ (m.range U V).1
  have he := congrArg (fun t => (1/G.dQ)*t) (massEq G U V)
  linarith only [hc,hm,hb,h₂,h₃,h₄,he]

include m in
theorem agreement (hd : 10^90 ≤ G.dQ) (f : P → T) (g : Q → T) :
    ∃ i ∈ used f g, outside G f g i ≤ 8*disagree G f g := by
  obtain ⟨i,hi,hmax⟩ := exists_max_image (used f g) (weight a c f g) (used_nonempty f g)
  have ht := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^90) hd
  exact ⟨i,hi,label_agreement (m.range _ _).1 (m.range _ _).2 (G.inc.nonneg fun _ => bit_nn _)
    ((h_le G).trans ht) ht (Pick.mpos G _ _)
    (largest_sum m f g i hmax) (outside_bound m f g i)⟩

include m in
theorem agreement_mode (hd : 10^90 ≤ G.dQ) (f : P → T) (g : Q → T) (i : T)
    (mode : ∀ j ∈ used f g, mass G (cell f j) (cell g j) ≤ mass G (cell f i) (cell g i)) :
    outside G f g i ≤ 8*disagree G f g := by
  obtain ⟨j,hj,h⟩ := agreement m hd f g
  have rel (i : T) : outside G f g i = 2 - mass G (cell f i) (cell g i) :=
    compl G _ _
  rw [rel] at h ⊢
  exact (sub_le_sub_left (mode j hj) _).trans h


include m in
theorem binary (hd : 10^90 ≤ G.dQ) (U : P → Prop) (V : Q → Prop) :
    min (mass G U V) (2-mass G U V) ≤ 8*cross G U V := by
  let f (x : P) := decide (U x)
  let g (q : Q) := decide (V q)
  obtain ⟨i,_,hi⟩ := agreement m hd f g
  have hd' : disagree G f g = cross G U V := by
    apply G.inc.congr
    intro e
    simp [f,g,ne_eq]
  rw [hd'] at hi
  cases i with
  | false =>
    have eq : outside G f g false = mass G U V := by
      apply G.inc.congr
      intro e
      simp [f,g,cell,Pick.neg]
    rw [eq] at hi
    exact (min_le_left _ _).trans hi
  | true =>
    have eq : outside G f g true = 2-mass G U V := by
      rw [←compl G U V]
      apply G.inc.congr
      intro e
      simp [f,g,cell,Pick.neg]
    rw [eq] at hi
    exact (min_le_right _ _).trans hi

end Labels

namespace Candidate
variable {X : Pick.Input} {j : Pick.Choice X selector} (h : Candidate X j)
open MaxGraph
include h

theorem agreement {T : Type} (f : j.s → T) (g : j.t → T) :
    ∃ i ∈ Labels.used f g, Labels.outside (G j) f g i ≤ 8*Labels.disagree (G j) f g :=
  Labels.agreement h.degrees.maximal h.degrees.dQ f g

theorem binary (U : j.s → Prop) (V : j.t → Prop) :
    min (mass (G j) U V) (2-mass (G j) U V) ≤ 8*cross (G j) U V :=
  Labels.binary h.degrees.maximal h.degrees.dQ U V

theorem joint (U : j.s → Prop) (V : j.t → Prop) :
    boxMass (G j) U V ≤ 1.01*(mass (G j) U V)^(1+gamma)+(1/(G j).dQ)*mass (G j) U V :=
  Labels.joint h.degrees.maximal h.degrees.dQ U V

theorem small (U : j.s → Prop) (V : j.t → Prop) {s : ℝ}
    (hs : mass (G j) U V ≤ s) :
    boxMass (G j) U V ≤ (1.01*s^gamma+1/(G j).dQ)*mass (G j) U V := by
  have z := Pick.mpos (G j) U V
  apply (h.joint U V).trans
  rw [Real.rpow_add_of_nonneg z zero_le_one gamma_pos.le,Real.rpow_one,
    mul_comm (mass (G j) U V),← mul_assoc,add_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow z hs gamma_pos.le) (by norm_num)) z) _

end Candidate

end RichCircles.Quant
end
