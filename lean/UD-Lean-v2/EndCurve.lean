module
public import EndProposition
public import Mathlib.RingTheory.MvPolynomial.Basic

@[expose] public section
noncomputable section
namespace RichCircles.Split
open Finset Cuts Walk Cuts.Arithmetic Filter
open scoped Classical

open Polynomial
abbrev Pow2 := Fin 2 →₀ ℕ
variable {f : Poly} {D : ℕ}

def top (f : Poly) (n : ℕ) := ∑ a ∈ f.support,
  if a 1 = n then C (f.coeff a) * X ^ a 0 else 0
def cut (f : Poly) (n : ℕ) (u v : ℂ) := ∑ a ∈ f.support, C (f.coeff a) * X ^ a 0 *
  (C v * (X - C u) + 1)^a 1 * (X-C u)^(n-a 1)

lemma powerBound (d : f.totalDegree ≤ D) (a : Pow2) (ha : a ∈ f.support) (i : Fin 2) :
    a i ≤ D := MvPolynomial.degreeOf_le_iff.mp ((MvPolynomial.degreeOf_le_totalDegree f i).trans d) a ha
lemma topDegree (d : f.totalDegree ≤ D) (n : ℕ) : (top f n).natDegree ≤ D := by
  apply natDegree_sum_le_of_forall_le
  intro a ha
  split
  · exact natDegree_mul_le.trans (by simpa using powerBound d a ha 0)
  · simp

lemma topNe {a : Pow2} (ha : a ∈ f.support) : top f (a 1) ≠ 0 := by
  have eq : (top f (a 1)).coeff (a 0) = f.coeff a := by
    rw [top,finsetSum_coeff,sum_eq_single_of_mem a ha]
    · simp [C_mul_X_pow_eq_monomial,coeff_monomial]
    intro i _ h
    split
    next e =>
      have he : i 0 ≠ a 0 := by
        intro q;apply h;ext j;fin_cases j <;> assumption
      simp [C_mul_X_pow_eq_monomial,coeff_monomial,he]
    · simp
  intro h
  exact MvPolynomial.mem_support_iff.mp ha (by rw [←eq,h];simp)

lemma cutDegree (d : f.totalDegree ≤ D) {n : ℕ} (hn : n ≤ D) (u v : ℂ) :
    (cut f n u v).natDegree ≤ 2*D := by
  have e : (C v * (X-C u) + 1).natDegree ≤ 1 :=
    natDegree_add_le _ _ |>.trans (max_le (natDegree_mul_le.trans (by simp)) (by simp))
  apply natDegree_sum_le_of_forall_le
  intro a ha
  apply natDegree_mul_le.trans
  apply le_trans (Nat.add_le_add_right natDegree_mul_le _)
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right natDegree_mul_le _) _)
  rw [natDegree_C,natDegree_pow,natDegree_X,natDegree_pow,natDegree_pow,natDegree_X_sub_C]
  have := Nat.mul_le_mul_left (a 1) e
  have := powerBound d a ha 0
  have := powerBound d a ha 1
  omega

lemma leading {n : ℕ} (e : ∀ a ∈ f.support, a 1 ≤ n) (u v : ℂ) :
    (cut f n u v).eval u = (top f n).eval u := by
  rw [cut,top,eval_finsetSum,eval_finsetSum]
  apply sum_congr rfl
  intro a ha
  have := e a ha
  by_cases k : a 1 = n
  · simp [k]
  · have hn : n-a 1 ≠ 0 := by omega
    simp [k,zero_pow hn]

lemma onCurve {n : ℕ} (e : ∀ a ∈ f.support, a 1 ≤ n) {x y u v : ℂ}
    (c : (x-u)*(y-v)=1) (h : atPoint (x,y) f = 0) :
    (cut f n u v).eval x = 0 := by
  have l : v*(x-u)+1 = y*(x-u) := by linear_combination -c
  have eq : atPoint (x,y) f = ∑ a ∈ f.support, f.coeff a * (x^a 0*y^a 1) := by
    simp [atPoint,MvPolynomial.eval_eq',Fin.prod_univ_two]
  rw [← mul_zero ((x-u)^n),← h,eq,mul_sum,cut,eval_finsetSum]
  apply sum_congr rfl
  intro a ha
  simp only [eval_mul,eval_pow,eval_add,eval_sub,eval_one,eval_C,eval_X,l,mul_pow]
  have b : (x-u)^n = (x-u)^a 1 * (x-u)^(n-a 1) := by rw [←pow_add,Nat.add_sub_of_le (e a ha)]
  conv_rhs => rw [b]
  ring

lemma zeroBound {T : Type} (s : Finset T) (z : T → ℂ) (hz : Function.Injective z)
    (p : ℂ[X]) (hp : p ≠ 0) (h : ∀ i ∈ s, p.eval (z i) = 0) : s.card ≤ p.natDegree :=
  (card_le_card_of_injOn (t := p.roots.toFinset) z
    (fun i hi => Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (h i hi))) hz.injOn).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' p))

theorem avoidCurve (d : f.totalDegree ≤ D) (h : f ≠ 0) :
    ∃ g : ℂ[X], g ≠ 0 ∧ g.natDegree ≤ D ∧
    ∀ u v : ℂ, g.eval u ≠ 0 → ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree ≤ 2*D ∧
      ∀ x y : ℂ, (x-u)*(y-v)=1 → atPoint (x,y) f = 0 → p.eval x = 0 := by
  obtain ⟨a,ha,e⟩ := exists_max_image f.support (fun a => a 1)
    (by simpa [←Finset.ne_empty_iff_nonempty] using h)
  refine ⟨top f (a 1),topNe ha,topDegree d _,fun u v hu =>
    ⟨cut f (a 1) u v,?_,cutDegree d (powerBound d a ha 1) u v,fun _ _ => onCurve e⟩⟩
  intro t;apply hu;rw [←leading e u v,t];simp

end RichCircles.Split
end
