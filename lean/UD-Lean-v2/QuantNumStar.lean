module
public import QuantNumLabels
public import ActualMark

@[expose] public section
noncomputable section
namespace RichCircles.Quant
set_option maxHeartbeats 800000

open Finset Cuts Walk Cuts.Arithmetic
open scoped Classical

/-! ## A.8. Counting bad crossings and double agreements.
These estimates are on the actual two-neighbour law conditional
on the centre. No independence between grids is required.
-/

namespace LocalGrid
variable (s : Star)

def p (j : ℕ) := s.q.E (s.hit j)
def b (j : ℕ) := s.miss j - p s j

lemma predict {f : ℝ} (hmin : ∀ i, s.error i ≤ 1/2) (hf : f ≤ s.q.E s.rate) :
    s.q.E s.error ≤ s.D ∧ f ≤ s.yes+s.D := by
  have he : s.q.E s.error ≤ s.D := by
    refine le_trans ?_ s.opposite.le
    apply s.q.mono
    intro i
    have hh := hmin i
    have hr := s.range i
    by_cases h : s.pred i <;> simp only [Star.error,h,ite_true,ite_false] at hh ⊢
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hr.2) (show 0 ≤ 2*s.rate i-1 by linarith)]
    · nlinarith only [mul_nonneg hr.1 (show 0 ≤ 1-2*s.rate i by linarith)]
  refine ⟨he,hf.trans ?_⟩
  apply le_trans _ (add_le_add_right he s.yes)
  unfold Star.yes
  rw [← s.q.add]
  apply s.q.mono
  intro i
  have h := (s.range i).2
  by_cases a : s.pred i <;> simp [Star.error,bit,a] ; linarith

lemma b_nonneg (j : ℕ) : 0 ≤ b s j := by
  apply sub_nonneg.mpr
  apply s.q.mono
  intro i
  apply (s.p i).mono
  intro x
  apply bitMono
  intro ht he
  exact (he.mp ht.2.2.2).1 ht.1

lemma bad_count : ∑ j ∈ s.labels, b s j ≤ 2*(s.q.E s.error+s.ι) := by
  let cost (j : ℕ) (i : s.Q) (x : s.P) :=
    bit (¬(s.label i x = j ↔ (¬s.pred i ∧ s.own i = j))) - bit (s.tagged j i x)
  have eb (j : ℕ) : b s j = s.edge (cost j) := by
    simp only [b,p,Star.edge,Star.miss,cost,Mass.sub]
    rfl
  have pt (i : s.Q) (x : s.P) :
      ∑ j ∈ s.labels, cost j i x ≤ 2*(bit (s.wrong i x)+bit (s.fail i x)) := by
    have hh : ∑ j ∈ s.labels, cost j i x ≤ 2 := by
      have he (j : ℕ) (_ : j ∈ s.labels) : cost j i x ≤
          bit (s.label i x = j) + bit (s.own i = j) := by
        apply (sub_le_self _ (bit_nn _)).trans
        by_cases h : s.label i x = j <;> by_cases k : s.own i = j <;>
          by_cases w : s.pred i <;> norm_num [bit,h,k,w]
      have hu := sum_le_sum he
      rw [sum_add_distrib,s.single _ (s.listed i x),s.single _ (s.listed' i)] at hu
      linarith
    by_cases h : s.wrong i x
    · rw [bit_of h]
      linarith [bit_nn (s.fail i x)]
    by_cases h' : s.fail i x
    · rw [bit_of h']
      linarith [bit_nn (s.wrong i x)]
    have eq (j : ℕ) : cost j i x = 0 := by
      have z : (¬(s.label i x = j ↔ (¬s.pred i ∧ s.own i = j))) ↔ s.tagged j i x := by
        unfold Star.tagged Star.wrong Star.fail at *
        grind
      unfold cost
      rw [z,sub_self]
    simp [eq,bit_not h,bit_not h']
  simp_rw [eb]
  rw [s.sumEdge cost]
  have hh := s.q.mono fun i => (s.p i).mono (pt i)
  simp only [Mass.mul,Mass.add,s.errorEq] at hh
  exact hh

lemma pair_count : ∑ j ∈ s.labels, (p s j)^2 ≤ s.yes*s.Z := by
  have single (i : s.Q) (x y : s.P) :
      ∑ j ∈ s.labels, bit (s.tagged j i x)*bit (s.tagged j i y) ≤
      bit (s.label i x = s.label i y ∧ s.other i x = s.other i y) := by
    rw [sum_eq_single_of_mem (s.label i x) (s.listed i x)]
    · by_cases a : s.tagged (s.label i x) i x
      · by_cases b : s.tagged (s.label i x) i y
        · have aux (z) (w : s.tagged (s.label i x) i z) : s.other i z = s.alt i :=
            (not_not.mp w.2.2.1).2.mpr ((not_not.mp w.2.1).mpr w.1)
          rw [bit_of a,bit_of b,bit_of (And.intro b.2.2.2.symm
            ((aux x a).trans (aux y b).symm)),one_mul]
        · rw [bit_not b,mul_zero]; exact bit_nn _
      · rw [bit_not a,zero_mul]; exact bit_nn _
    · intro j _ h
      rw [bit_not (show ¬ s.tagged j i x from fun t => h t.2.2.2.symm),zero_mul]
  have z : s.q.E (fun i => ∑ j ∈ s.labels, (s.hit j i)^2) ≤ s.Z := by
    apply s.q.mono
    intro i
    have h := (s.p i).mono (fun x => (s.p i).mono (single i x))
    simp only [←Mass.sum,Mass.mul,Mass.right] at h
    simpa only [Star.hit,sq] using h
  have ht (j : ℕ) (_ : j ∈ s.labels) :
      (p s j)^2 ≤ s.yes * s.q.E (fun i => (s.hit j i)^2) := by
    refine s.q.product _ _ _ (fun _ => bit_nn _) (fun _ => sq_nonneg _) ?_
    intro i
    by_cases h : s.pred i
    · rw [bit_of h,one_mul]
    · simp [s.support j i h]
  have hu := sum_le_sum ht
  rw [←mul_sum,s.q.sum _ (fun j i => (s.hit j i)^2)] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left z (s.q.nn fun _ => bit_nn _))

end LocalGrid

end RichCircles.Quant
end
