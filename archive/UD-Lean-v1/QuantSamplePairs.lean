module
public import RichCircles.Statement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Pair counting on finite families, including the endpoints k = 2 and P = ∅. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant

open Finset
open scoped Classical ComplexConjugate

/-- Number of incidences at q, viewed as a real. -/
def count (P : Finset ℂ) (q : ℂ) : ℝ :=
  ((P.filter fun p => dist p q = 1).card : ℝ)

/-- Count incidences at q precisely if its circle is k-rich. -/
def heavy (P : Finset ℂ) (k : ℕ) (q : ℂ) : ℝ :=
  if Rich P k q then count P q else 0

lemma heavy_nonneg (P : Finset ℂ) (k : ℕ) (q : ℂ) : 0 ≤ heavy P k q := by
  unfold heavy count
  split <;> positivity

/-- Chord calculation from ActualCommon, kept independent of the graph modules. -/
private lemma chord_center {x y u v : ℂ} (ne : x ≠ y)
    (a : dist x u = 1) (b : dist y u = 1) (c : dist x v = 1) (d : dist y v = 1) :
    u = v ∨ u + v = x + y := by
  simp only [dist_eq_norm] at a b c d
  have eq (p q : ℂ) (h : ‖p-q‖=1) : (p-q)*(conj p-conj q) = 1 := by
    rw [← map_sub,Complex.mul_conj,Complex.normSq_eq_norm_sq,h]; norm_num
  have diff (i : ℂ) (h : ‖x-i‖=1) (k : ‖y-i‖=1) :
      (x-i)*(y-i)*(conj x-conj y) = y-x := by
    rw [show (x-i)*(y-i)*(conj x-conj y) =
      (y-i)*((x-i)*(conj x-conj i)) - (x-i)*((y-i)*(conj y-conj i)) by ring,
      eq x i h,eq y i k]
    ring
  have hc := mul_right_cancel₀ (sub_ne_zero.mpr ((starRingEnd ℂ).injective.ne ne))
    ((diff u a b).trans (diff v c d).symm)
  have t : (u-v)*(u+v-(x+y)) = 0 := by
    rw [show (u-v)*(u+v-(x+y)) = (x-u)*(y-u) - (x-v)*(y-v) by ring, hc, sub_self]
  exact (mul_eq_zero.mp t).imp sub_eq_zero.mp sub_eq_zero.mp

lemma pair_multiplicity (Q : Finset ℂ) {x y : ℂ} (hxy : x ≠ y) :
    (Q.filter (fun q => dist x q = 1 ∧ dist y q = 1)).card ≤ 2 := by
  let S := Q.filter (fun q => dist x q = 1 ∧ dist y q = 1)
  by_cases hS : S.Nonempty
  · obtain ⟨u,hu⟩ := hS
    apply le_trans (card_le_card (show S ⊆ {u,x+y-u} from ?_)) card_le_two
    intro v hv
    obtain ⟨a,b⟩ := (mem_filter.mp hu).2
    obtain ⟨c,d⟩ := (mem_filter.mp hv).2
    simp only [mem_insert, mem_singleton]
    rcases chord_center hxy a b c d with h | h
    · exact .inl h.symm
    · exact .inr (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h))
  · change S.card ≤ 2
    simp [not_nonempty_iff_eq_empty.mp hS]

lemma pair_sum (P Q : Finset ℂ) :
    ∑ q ∈ Q, ((P.filter (fun p => dist p q = 1)).offDiag.card : ℝ)
      ≤ 2 * (P.card : ℝ)^2 := by
  let h := fun (z : ℂ × ℂ) (q : ℂ) => dist z.1 q = 1 ∧ dist z.2 q = 1
  have eq (q : ℂ) :
      ((P.filter (fun p => dist p q = 1)).offDiag.card : ℝ) =
        ∑ z ∈ P.offDiag, if h z q then (1 : ℝ) else 0 := by
    have e : (P.filter (fun p => dist p q = 1)).offDiag =
        P.offDiag.filter (fun z => h z q) := by
      ext z
      simp only [mem_offDiag, mem_filter, h]
      tauto
    rw [e,← sum_filter]
    simp
  simp_rw [eq]
  rw [sum_comm]
  calc
    _ ≤ ∑ _z ∈ P.offDiag, (2 : ℝ) := by
      apply sum_le_sum
      intro z hz
      rw [← sum_filter]
      simpa only [sum_const,nsmul_eq_mul,mul_one] using
        (show ((Q.filter fun q => h z q).card : ℝ) ≤ 2 by
          exact_mod_cast pair_multiplicity Q (mem_offDiag.mp hz).2.2)
    _ ≤ 2 * (P.card : ℝ)^2 := by
      have hd : P.offDiag.card ≤ P.card * P.card := by
        rw [offDiag_card]
        exact Nat.sub_le _ _
      have hcast : (P.offDiag.card : ℝ) ≤ (P.card : ℝ) * P.card := by exact_mod_cast hd
      rw [sum_const,nsmul_eq_mul]
      linarith

private lemma many_pairs (k d : ℕ) (hk : 2 ≤ k) (h : k ≤ d) :
    k * d ≤ 2 * (d*d-d) := by
  have e : d ≤ d*d := by nlinarith
  have t := Nat.sub_add_cancel e
  nlinarith

/-- Applies even at scales below the range of the rich-circle theorem. -/
theorem pair_heavy (P Q : Finset ℂ) {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) * (∑ q ∈ Q, heavy P k q) ≤ 4 * (P.card : ℝ)^2 := by
  calc
    _ ≤ 2 * ∑ q ∈ Q, ((P.filter (fun p => dist p q = 1)).offDiag.card : ℝ) := by
      rw [mul_sum,mul_sum]
      apply sum_le_sum
      intro q _
      unfold heavy
      split
      next h =>
        unfold Rich at h
        unfold count
        rw [offDiag_card]
        exact_mod_cast many_pairs k _ hk h
      next => simp only [mul_zero]; positivity
    _ ≤ _ := by linarith only [pair_sum P Q]

end RichCircles.Quant
end
