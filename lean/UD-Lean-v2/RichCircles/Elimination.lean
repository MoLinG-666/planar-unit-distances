module

public import RichCircles.Minimal

/-! A finite elimination proof of the descent and height estimate on p. 15.
A column index is an ordered pair. Zero diagonal positions are excluded later.
There are at most 36 indices, independently of the number of rows or the field. -/
@[expose] public section
namespace RichCircles
noncomputable section
open Finset Height
abbrev Col := J × J
variable {I K F : Type*} [Field K] [Field F]

/-- A nonzero linear dependence on columns indexed by s, over an extension F. -/
def Dep (φ : K →+* F) (A : I → Col → K) (s : Finset Col) : Prop :=
  ∃ c : Col → F, (∃ p ∈ s, c p ≠ 0) ∧ ∀ i, ∑ p ∈ s, c p * φ (A i p) = 0

/-- Eliminate column p at pivot row r, without division. -/
def elimCol (A : I → Col → K) (r : I) (p : Col) (i : I) (q : Col) :=
  A i q * A r p - A i p * A r q

theorem depElim {φ : K →+* F} {A : I → Col → K} {s : Finset Col}
    {r : I} {p : Col} (hp : p ∉ s) (pivot : A r p ≠ 0)
    (dep : Dep φ A (insert p s)) : Dep φ (elimCol A r p) s := by
  obtain ⟨c, ⟨q,hq,hcq⟩, rel⟩ := dep
  simp only [sum_insert hp] at rel
  refine ⟨c, ?_, ?_⟩
  · by_contra hnone
    have zero : ∀ t ∈ s, c t = 0 := by
      intro t ht
      by_contra hn
      exact hnone ⟨t, ht, hn⟩
    have hz : ∑ t ∈ s, c t * φ (A r t) = 0 :=
      sum_eq_zero (fun t ht => by rw [zero t ht, zero_mul])
    rcases mem_insert.mp hq with he | hq'
    · subst q
      have hh := rel r
      rw [hz, add_zero] at hh
      exact (mul_ne_zero hcq ((map_ne_zero_iff φ φ.injective).mpr pivot)) hh
    · exact hcq (zero q hq')
  · intro i
    calc
      _ = (∑ q ∈ s, c q * φ (A i q)) * φ (A r p) -
            (∑ q ∈ s, c q * φ (A r q)) * φ (A i p) := by
              rw [sum_mul, sum_mul, ← sum_sub_distrib]
              apply sum_congr rfl
              intro t _
              simp only [elimCol, map_sub, map_mul]
              ring
      _ = 0 := by
        rw [eq_neg_of_add_eq_zero_right (rel i), eq_neg_of_add_eq_zero_right (rel r)]
        ring

/-- Lift a dependence of the reduced matrix back to the initial columns. -/
def back (s : Finset Col) (A : I → Col → K) (r : I) (p : Col) (e : Col → K) (q : Col) :=
  if q = p then -(∑ t ∈ s, e t * A r t) else e q * A r p

theorem backRel {A : I → Col → K} {s : Finset Col} {r : I} {p : Col} (hp : p ∉ s)
    {e : Col → K} (rel : ∀ i, ∑ q ∈ s, e q * elimCol A r p i q = 0) (i : I) :
    ∑ q ∈ insert p s, back s A r p e q * A i q = 0 := by
  rw [sum_insert hp]
  have hs : (∑ q ∈ s, back s A r p e q * A i q) = ∑ q ∈ s, e q * A r p * A i q := by
    apply sum_congr rfl
    intro q hq
    have hn : q ≠ p := by rintro rfl; exact hp hq
    rw [back, ite_eq_right hn]
  rw [hs, back, ite_eq_left rfl, neg_mul, neg_add_eq_sub, sum_mul, ← sum_sub_distrib]
  refine Eq.trans ?_ (rel i)
  apply sum_congr rfl
  intro q _
  unfold elimCol
  ring

variable [NumberField K]

theorem heightMul (x y : K) : h (x * y) ≤ h x + h y := by
  unfold h
  rw [← add_div]
  exact div_le_div_of_nonneg_right (logHeight₁_mul_le x y) (weightPositive K).le

theorem heightSub (x y : K) : h (x - y) ≤ 1 + h x + h y := by
  have hw := weightPositive K
  have hl : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (x := 2) (by norm_num)]
  unfold h
  refine (div_le_div_of_nonneg_right (logHeight₁_sub_le x y) hw.le).trans ?_
  rw [add_div, add_div, mul_comm _ (Real.log 2), mul_div_cancel_right₀ _ hw.ne']
  exact add_le_add (add_le_add hl le_rfl) le_rfl

lemma colCard (s : Finset Col) : s.card ≤ 36 := by
  simpa [Col, J] using card_le_univ s

lemma rowHeight (s : Finset Col) (e a : Col → K) (B D : ℝ)
    (hn : 0 ≤ D + B) (he : ∀ q ∈ s, h (e q) ≤ D) (ha : ∀ q ∈ s, h (a q) ≤ B) :
    h (-(∑ q ∈ s, e q * a q)) ≤ 36 + 36 * (D + B) := by
  have hw := weightPositive K
  have hc : (s.card : ℝ) ≤ 36 := by exact_mod_cast colCard s
  have hl : Real.log s.card ≤ 36 := by
    by_cases hz : s.card = 0
    · simp [hz]
    · have hp : (0 : ℝ) < s.card := by exact_mod_cast Nat.pos_of_ne_zero hz
      linarith [Real.log_le_sub_one_of_pos hp]
  have ht : ∑ q ∈ s, logHeight₁ (e q * a q) ≤
      ∑ _q ∈ s, (D + B) * (totalWeight K : ℝ) := by
    apply sum_le_sum
    intro q hq
    exact (div_le_iff₀ hw).mp ((heightMul (e q) (a q)).trans (add_le_add (he q hq) (ha q hq)))
  unfold h
  rw [logHeight₁_neg]
  refine (div_le_iff₀ hw).mpr ((logHeight₁_sum_le s (fun q => e q * a q)).trans ?_)
  rw [add_mul (36 : ℝ) (36 * (D + B))]
  apply add_le_add
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hl hw.le
  · refine ht.trans ?_
    rw [sum_const, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hn) hw.le


/-- A dependence over an extension gives a dependence of bounded height
over K on the same allowed set of columns. The bound is deliberately coarse. -/
theorem descend (φ : K →+* F) (s : Finset Col) (A : I → Col → K) (B : ℝ)
    (hB : 1 ≤ B) (hA : ∀ i q, h (A i q) ≤ B) (dep : Dep φ A s) :
    ∃ d : Col → K, (∃ q ∈ s, d q ≠ 0) ∧ (∀ i, ∑ q ∈ s, d q * A i q = 0) ∧
      ∀ q ∈ s, h (d q) ≤ (512 : ℝ) ^ s.card * B := by
  induction s using Finset.induction_on generalizing A B with
  | empty =>
    obtain ⟨_, ⟨q, hq, _⟩, _⟩ := dep
    exact False.elim (notMem_empty q hq)
  | @insert p s hp ih =>
    rw [card_insert_of_notMem hp, pow_succ]
    have hpow : 1 ≤ (512 : ℝ) ^ s.card := one_le_pow₀ (by norm_num)
    have hscale := mul_le_mul_of_nonneg_right hpow (show 0 ≤ B by linarith)
    by_cases piv : ∃ r, A r p ≠ 0
    · obtain ⟨r, hr⟩ := piv
      have hred : ∀ i q, h (elimCol A r p i q) ≤ 5 * B := by
        intro i q
        apply (heightSub (A i q * A r p) (A i p * A r q)).trans
        linarith only [heightMul (A i q) (A r p), heightMul (A i p) (A r q),
          hA i q, hA i p, hA r q, hA r p, hB]
      obtain ⟨e, ⟨t, ht, het⟩, rel, he⟩ :=
        ih _ (5 * B) (by linarith) hred (depElim hp hr dep)
      have htp : t ≠ p := by rintro rfl; exact hp ht
      refine ⟨back s A r p e, ⟨t, mem_insert_of_mem ht, ?_⟩, backRel hp rel, ?_⟩
      · rw [back, ite_eq_right htp]
        exact mul_ne_zero het hr
      · intro q hq
        by_cases hqp : q = p
        · rw [back, ite_eq_left hqp]
          apply (rowHeight s e (A r) B (512 ^ s.card * (5 * B)) (by linarith only [hscale,hB])
            he (fun a _ => hA r a)).trans
          linarith only [hscale,hB]
        · rw [back, ite_eq_right hqp]
          have hqs := (mem_insert.mp hq).resolve_left hqp
          exact (heightMul (e q) (A r p)).trans (by linarith only [he q hqs,hA r p,hscale,hB])
    · have hz : ∀ i, A i p = 0 := fun i => by
        by_contra hh
        exact piv ⟨i,hh⟩
      refine ⟨fun q => if q = p then 1 else 0, ⟨p, mem_insert_self .., by simp⟩, ?_, ?_⟩
      · intro i
        apply sum_eq_zero
        intro q _
        by_cases e : q = p
        · simp [e, hz]
        · simp [e]
      · intro q _
        have hpos : 0 ≤ 512 ^ s.card * 512 * B := by linarith only [hscale, hB]
        by_cases e : q = p <;> simpa [e,h,logHeight₁_zero,logHeight₁_one] using hpos

end
end RichCircles
