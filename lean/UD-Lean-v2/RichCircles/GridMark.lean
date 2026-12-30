module

public import RichCircles.GridSum

/-! The prediction and marking calculation, using the two graph estimates
only for the chosen coordinate and binary marks. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts
open Finset
open scoped Classical

/-- Label j has combined point and predicting-zero centre mass size j.
matched j counts the corresponding edges. hit j is the fraction of good
marked neighbours at predicting-one centres, and zero elsewhere.
The small set constant is expressed via a fixed mass scale 1/H. -/
structure Mark (H f ι D Z : ℝ) where
  Q : Type
  q : Mass Q
  rate : Q → ℝ
  yes : Q → Prop
  localMin : ∀ i, (if yes i then 1-rate i else rate i) ≤ 1/2
  range : ∀ i, 0 ≤ rate i ∧ rate i ≤ 1
  rename : q.E (fun i => bit (yes i)) ≤ 1/2
  minority : f ≤ q.E rate
  opposite : q.E (fun i => 2 * rate i * (1-rate i)) = D
  labels : Finset ℕ
  size : ℕ → ℝ
  matched : ℕ → ℝ
  mass : ∑ j ∈ labels, size j ≤ 2
  matching : 1 - q.E (fun i => bit (yes i)) -
    (q.E (fun i => if yes i then 1-rate i else rate i) + ι) ≤ ∑ j ∈ labels, matched j
  small : ∀ j ∈ labels, H * size j < 1 → matched j ≤ size j / 16
  hit : ℕ → Q → ℝ
  support : ∀ j ∈ labels, ∀ i, ¬yes i → hit j i = 0
  cell : ∀ j ∈ labels, q.E (fun i => (hit j i)^2) ≤ Z
  agreement : ∀ j ∈ labels, min (size j) (q.E (fun i => bit (yes i))) ≤
    H * (q.E (fun i => if yes i then 1-rate i else rate i) + ι + q.E (hit j))

namespace Mark
variable {H f ι D Z : ℝ} (m : Mark H f ι D Z)
def y := m.q.E fun i => bit (m.yes i)
def err := m.q.E fun i => if m.yes i then 1-m.rate i else m.rate i

lemma predict : m.err ≤ D ∧ f ≤ m.y + D := by
  have he : m.err ≤ D := by
    refine le_trans ?_ m.opposite.le
    apply m.q.mono
    intro i
    have hh := m.localMin i
    have hr := m.range i
    by_cases h : m.yes i <;> simp only [h,ite_true,ite_false] at hh ⊢
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hr.2) (show 0 ≤ 2*m.rate i-1 by linarith)]
    · nlinarith only [mul_nonneg hr.1 (show 0 ≤ 1-2*m.rate i by linarith)]
  refine ⟨he,m.minority.trans ?_⟩
  apply le_trans _ (add_le_add_right he m.y)
  unfold y err
  rw [← m.q.add]
  apply m.q.mono
  intro i
  have h := (m.range i).2
  by_cases a : m.yes i <;> simp [bit,a]; linarith

lemma heavy (e : D+ι < 1/4) : ∃ j ∈ m.labels, 1 ≤ H*m.size j := by
  by_contra! h
  have hs := sum_le_sum (fun j hj => m.small j hj (h j hj))
  simp only [div_eq_mul_inv,← sum_mul] at hs
  have he := m.predict.1
  unfold err at he
  linarith only [m.matching,m.mass,hs,m.rename,he,e]

lemma hitSquare (j : ℕ) (hj : j ∈ m.labels) :
    m.q.E (m.hit j)^2 ≤ m.y * Z := by
  have hy : 0 ≤ m.y := m.q.nn (fun _ => bit_nn _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (m.cell j hj) hy)
  refine m.q.product _ _ _ (fun _ => bit_nn _) (fun _ => sq_nonneg _) ?_
  intro i
  by_cases h : m.yes i
  · rw [bit_of h,one_mul]
  · simp [m.support j hj i h]

include m in
theorem detect (hH : 1 ≤ H) (hi : 0 ≤ ι) (hz : 0 ≤ Z) (hf : f ≤ 1/2) :
    f ≤ 4*H^4*(D+Z+ι) := by
  have hd : 0 ≤ D := by
    rw [← m.opposite]
    exact m.q.nn fun i => mul_nonneg (mul_nonneg (by norm_num) (m.range i).1)
      (sub_nonneg.mpr (m.range i).2)
  have hh : 1 ≤ H^2 := one_le_pow₀ hH
  have h4 : 1 ≤ H^4 := one_le_pow₀ hH
  have hh4 : H^2 ≤ H^4 := by nlinarith only [hh]
  by_cases e : D+ι < 1/4
  · obtain ⟨j,hj,hj'⟩ := m.heavy e
    have hy : 0 ≤ m.y := m.q.nn (fun _ => bit_nn _)
    have h1 : m.y ≤ H * min (m.size j) m.y := by
      rcases le_total (m.size j) m.y with h|h
      · rw [min_eq_left h]
        have h0 : m.y ≤ 1/2 := m.rename
        linarith
      · rw [min_eq_right h]; exact le_mul_of_one_le_left hy hH
    have h2 : m.y ≤ H^2 * (D+ι+m.q.E (m.hit j)) := by
      rw [sq,mul_assoc]
      have h0 : 0 ≤ H := by linarith
      exact h1.trans (mul_le_mul_of_nonneg_left ((m.agreement j hj).trans
        (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left m.predict.1 _) _) h0)) h0)
    have am : 2*H^2*m.q.E (m.hit j) ≤ m.y + H^4*Z := by
      by_contra! bad
      have hp := mul_self_lt_mul_self (show 0 ≤ m.y+H^4*Z by positivity) bad
      linarith only [hp,sq_nonneg (m.y-H^4*Z),
        mul_le_mul_of_nonneg_left (m.hitSquare j hj) (show 0 ≤ 4*H^4 by positivity)]
    linarith only [m.predict.2,h2,am,mul_le_mul_of_nonneg_right hh4 (add_nonneg hd hi),
      mul_le_mul_of_nonneg_right h4 hd,mul_nonneg (show 0 ≤ H^4 by positivity) hi,
      mul_nonneg (show 0 ≤ H^4 by positivity) hz, hd]
  · linarith only [hf,e,hz,mul_le_mul_of_nonneg_right h4 (show 0 ≤ D+Z+ι by positivity)]
end Mark
end RichCircles.Cuts
end
