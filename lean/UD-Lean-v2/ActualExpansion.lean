module
public import PlaceConclusion

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk Finset Filter GridPatterns
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {π : Partition Q} {p : Params}


namespace Edge
variable (G : Graph P Q)
def mass (U : P → Prop) (V : Q → Prop) :=
  G.inc.E fun e => bit (U e.1) + bit (V e.2)
def boxMass (U : P → Prop) (V : Q → Prop) :=
  G.inc.E fun e => bit (U e.1 ∧ V e.2)
def cross (U : P → Prop) (V : Q → Prop) :=
  G.inc.E fun e => bit (¬(U e.1 ↔ V e.2))

lemma split {T : Type} [Fintype T] (f : T → ℝ) (i : T) :
    ∑ j, bit (i = j) * f j = f i := by simp [bit]
lemma one {T : Type} [Fintype T] (i : T) :
    ∑ j, bit (i = j) = 1 := by simp [bit]

lemma rect_le (U : P → Prop) (V : Q → Prop) : boxMass G U V ≤ mass G U V :=
  G.inc.mono fun _ => (bitMono And.left).trans (le_add_of_nonneg_right (bit_nn _))

lemma massEq (U : P → Prop) (V : Q → Prop) :
    mass G U V = G.μ.E (fun x => bit (U x)) + G.κ.E (fun q => bit (V q)) := by
  rw [mass,Law.add]
  congr 1
  · change (G.μ.E fun x => (G.centers x).E fun _ => bit (U x)) = _
    simp only [Law.const]
  · rw [G.byCenter]; simp only [Law.const]

lemma crossEq (U : P → Prop) (V : Q → Prop) :
    cross G U V = mass G U V - 2*boxMass G U V := by
  unfold cross mass boxMass
  rw [← Law.scale,← Law.sub]
  apply G.inc.congr
  intro e
  by_cases h : U e.1 <;> by_cases k : V e.2 <;> norm_num [bit,h,k]

lemma compl (U : P → Prop) (V : Q → Prop) :
    mass G (fun x => ¬U x) (fun q => ¬V q) = 2-mass G U V := by
  unfold mass
  rw [eq_sub_iff_add_eq,← Law.add,← G.inc.const 2]
  apply G.inc.congr
  intro e
  by_cases h : U e.1 <;> by_cases k : V e.2 <;> norm_num [bit,h,k]
end Edge

open Edge
structure Expansion (G : Graph P Q) (p : Params) : Prop where
  tiny : ∀ U V, p.H*mass G U V < 1 → boxMass G U V ≤ mass G U V/16
  binary : ∀ U V, min (mass G U V) (2-mass G U V) ≤ (p.H/2)*cross G U V
  small : ∀ U V, mass G U V ≤ 2*p.H*p.τ → boxMass G U V ≤ p.η*mass G U V

namespace Expansion
variable (b : Expansion G p)
include b
lemma agreement {T : Type} [Fintype T] [Nonempty T] (f : P → T) (g : Q → T) :
    ∃ j : T, mass G (fun x => f x ≠ j) (fun q => g q ≠ j) ≤
      p.H * G.inc.E (fun e => bit (f e.1 ≠ g e.2)) := by
  let m := fun j => mass G (fun x => f x = j) (fun q => g q = j)
  let d := fun j => cross G (fun x => f x = j) (fun q => g q = j)
  have hm : ∑ j, m j = 2 := by
    unfold m mass
    rw [← G.inc.sum univ (fun j e => bit (f e.1=j) + bit (g e.2=j))]
    simp only [sum_add_distrib,one,Law.const]; norm_num
  have hd : ∑ j, d j = 2 * G.inc.E (fun e => bit (f e.1 ≠ g e.2)) := by
    unfold d cross
    rw [← G.inc.sum univ (fun j e => bit (¬(f e.1=j ↔ g e.2=j))),← Law.scale]
    apply G.inc.congr
    intro e
    by_cases he : f e.1 = g e.2
    · simp [he,bit]
    have h (j : T) : bit (¬(f e.1=j ↔ g e.2=j)) = bit (f e.1=j)+bit (g e.2=j) := by
      by_cases a : f e.1 = j <;> by_cases c : g e.2 = j
      · exact (he (a.trans c.symm)).elim
      all_goals simp [bit,a,c]
    simp only [h,sum_add_distrib,one,bit_of he]; norm_num
  obtain ⟨j,_,hj⟩ := exists_max_image univ m univ_nonempty
  refine ⟨j,?_⟩
  rw [show mass G (fun x => f x ≠ j) (fun q => g q ≠ j) = 2-m j from compl _ _ _]
  have hs := sum_le_sum (s := univ) (fun i _ => b.binary (fun x => f x=i) (fun q => g q=i))
  change ∑ i, min (m i) (2-m i) ≤ ∑ i, p.H/2 * d i at hs
  rw [← mul_sum,hd] at hs
  rcases le_total (m j) 1 with h|h
  · have e (i) : min (m i) (2-m i) = m i :=
      min_eq_left (by linarith only [h,hj i (mem_univ _)])
    simp_rw [e,hm] at hs
    have z : 0 ≤ m j := G.inc.nonneg fun _ => add_nonneg (bit_nn _) (bit_nn _)
    linarith only [hs,z]
  · have hh := b.binary (fun x => f x=j) (fun q => g q=j)
    change min (m j) (2-m j) ≤ p.H/2 * d j at hh
    rw [min_eq_right (by linarith only [h])] at hh
    have he : d j ≤ ∑ i, d i :=
      single_le_sum (f := d) (fun _ _ => G.inc.nonneg fun _ => bit_nn _) (mem_univ _)
    rw [hd] at he
    linarith only [hh,mul_le_mul_of_nonneg_left he (show 0 ≤ p.H by linarith [p.hH])]
end Expansion

end RichCircles.Cuts.Arithmetic
end
