module

public import RichCircles.GridStar

/-! Derive the marking data from the observed incident bits and labels
using only the small-set inequality and binary agreement. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts
open Finset
open scoped Classical

lemma Mass.sum {X : Type*} (p : Mass X) (s : Finset ℕ) (f : ℕ → X → ℝ) :
    (∑ j ∈ s, p.E (f j)) = p.E (fun i => ∑ j ∈ s, f j i) := by
  simp only [Mass.E,mul_sum]
  exact sum_comm

namespace Star
variable (s : Star)

lemma single (j : ℕ) (h : j ∈ s.labels) :
    ∑ k ∈ s.labels, bit (j = k) = 1 := by
  rw [sum_eq_single_of_mem j h (fun k _ hk => bit_not (Ne.symm hk)),bit_of rfl]

lemma sumEdge (f : ℕ → s.Q → s.P → ℝ) :
    (∑ j ∈ s.labels, s.edge (f j)) =
      s.edge (fun i x => ∑ j ∈ s.labels, f j i x) := by
  unfold edge
  rw [s.q.sum _ (fun j i => (s.p i).E (f j i))]
  exact s.q.cong fun i => (s.p i).sum _ (fun j x => f j i x)

lemma mass : (∑ j ∈ s.labels, s.size j) ≤ 2 := by
  have he (i : s.Q) (x : s.P) : (∑ j ∈ s.labels, (bit (s.label i x = j) +
      bit (¬s.pred i ∧ s.own i = j))) ≤ 2 := by
    rw [sum_add_distrib,s.single _ (s.listed i x)]
    by_cases h : s.pred i
    · simp [bit,h]
    · simp only [h,not_false_eq_true,true_and,s.single _ (s.listed' i)]; norm_num
  unfold size
  rw [s.sumEdge (fun j i x => bit (s.label i x = j) + bit (¬s.pred i ∧ s.own i = j))]
  have hh := s.q.mono (fun i => (s.p i).mono (g := fun _ => 2) (he i))
  simp only [s.unitP,s.q.const,s.unit,mul_one] at hh
  exact hh

lemma missing (j : ℕ) : s.yes ≤ 2-s.size j := by
  have pt (i : s.Q) (x : s.P) : bit (s.label i x = j) + bit (¬s.pred i ∧ s.own i = j) ≤
      2-bit (s.pred i) := by
    by_cases h : s.pred i
    · rw [bit_of h,bit_not (show ¬(¬s.pred i ∧ s.own i = j) from fun k => k.1 h)]
      linarith [bit_le (s.label i x = j)]
    · rw [bit_not h]; linarith [bit_le (s.label i x = j),bit_le (¬s.pred i ∧ s.own i = j)]
  have he := s.q.mono fun i => (s.p i).mono (pt i)
  simp only [s.unitP] at he
  rw [Mass.sub,Mass.const,s.unit,mul_one] at he
  unfold yes size edge
  linarith only [he]

lemma matchMass : 1 - s.yes - (s.q.E s.error + s.ι) ≤ ∑ j ∈ s.labels, s.matched j := by
  have pt (i : s.Q) (x : s.P) : 1 - bit (s.pred i) - (bit (s.wrong i x)+bit (s.fail i x))
      ≤ ∑ j ∈ s.labels, bit (s.label i x = j ∧ ¬s.pred i ∧ s.own i = j) := by
    have hh := sum_nonneg (s := s.labels) (f := fun j => bit (s.label i x = j ∧ ¬s.pred i ∧ s.own i = j))
        (fun _ _ => bit_nn _)
    have a := bit_nn (s.wrong i x)
    have b := bit_nn (s.fail i x)
    by_cases h : s.pred i
    · rw [bit_of h]; linarith
    rw [bit_not h]
    by_cases z : s.wrong i x
    · rw [bit_of z]; linarith
    by_cases w : s.fail i x
    · rw [bit_of w]; linarith
    have he := (not_not.mp w).1.mpr (mt (not_not.mp z).mp h)
    simp only [he,h,not_false_eq_true,true_and,and_self,s.single _ (s.listed' i)]
    linarith
  have he := s.q.mono fun i => (s.p i).mono (pt i)
  simp only [Mass.sub,Mass.add,s.errorEq,s.unitP] at he
  rw [s.q.const,s.unit,mul_one] at he
  unfold matched
  rw [s.sumEdge (fun j i x => bit (s.label i x = j ∧ ¬s.pred i ∧ s.own i = j))]
  exact he

def marking {H f : ℝ} (hH : 1 ≤ H) (hpred : ∀ i, s.error i ≤ 1/2)
    (hy : s.yes ≤ 1/2) (hf : f ≤ s.q.E s.rate)
    (small : ∀ j ∈ s.labels, H*s.size j < 1 → s.matched j ≤ s.size j / 16)
    (agree : ∀ j ∈ s.labels, min (s.size j) (2-s.size j) ≤ H*s.miss j) :
    Mark H f s.ι s.D s.Z where
  Q := s.Q
  q := s.q
  rate := s.rate
  yes := s.pred
  localMin := hpred
  range := s.range
  rename := hy
  minority := hf
  opposite := s.opposite
  labels := s.labels
  size := s.size
  matched := s.matched
  mass := s.mass
  matching := s.matchMass
  small := small
  hit := s.hit
  support j _ := s.support j
  cell j _ := s.cell j
  agreement j hj := (min_le_min le_rfl (s.missing j)).trans
    ((agree j hj).trans (mul_le_mul_of_nonneg_left (s.disagree j) (by linarith)))

end Star
end RichCircles.Cuts
end
