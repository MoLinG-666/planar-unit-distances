module
public import QuantDetLocal

/-! Weights may have been fixed before choosing the minors. At every omitted
finite place the table entries are units. Thus the denominator determinant has
log modulus at most zero there. The product formula gives a nonnegative sum
over the retained places, which suffices for the common upper bound. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant
open NumberField Real Finset Cuts Cuts.Arithmetic
open scoped Classical

variable {K I : Type*} [Field K] [NumberField K] {u : I → J → K}
  {S : Finset (FinitePlace K)} {E₀ : ℝ} {U : I → Index K → ℝ} {V : J → Index K → ℝ}

private lemma truncated_product {x : K} (hn : x ≠ 0)
    (outside : ∀ w : FinitePlace K, w ∉ S → log (w x) ≤ 0) :
    0 ≤ (weights S).E (fun v => log ((md v).ab x)) := by
  let T := S ∪ active {x}
  have ht : Covers T x := fun w hw =>
    covers (T := {x}) (mem_singleton_self x) hn w (fun h => hw (mem_union_right _ h))
  rw [← normalizedProduct T hn ht, average, average]
  apply div_le_div_of_nonneg_right _ (degree_pos K).le
  apply add_le_add le_rfl
  exact sum_le_sum_of_subset_of_nonpos (subset_union_left (s₂ := active {x}))
    (fun w _ hw => outside w hw)

private lemma determinant_product (D : RatioMinors u) (hu : ∀ i j, u i j ≠ 0)
    (hc : ∀ i j, Covers S (u i j)) :
    0 ≤ (weights S).E (fun v => log ((md v).ab D.B.det)) := by
  apply truncated_product D.hnB
  intro w hw
  have h := determinant_local D D.B D.entryB D.hnB hu (.inr w) (fun _ => 0) (fun _ => 0)
  change log (w D.B.det) ≤ 0 + ∑ l, ∑ j, |log (w (u (D.rows l) j)) - 0 + 0| at h
  simpa [fun i j => hc i j w hw] using h

private lemma average_sum {X Y : Type*} [Fintype Y] (p : Mass X) (f : Y → X → ℝ) :
    p.E (fun x => ∑ y, f y x) = ∑ y, p.E (f y) := by
  simp only [Mass.E, mul_sum]
  rw [sum_comm]

private lemma average_row (i : I)
    (err : ∀ i j, (weights S).E (fun v =>
      |log ((md v).ab (u i j)) - U i v + V j v|) ≤ E₀) :
    (weights S).E (fun v => rowCost (md v).ab u (fun t => U t v) (fun j => V j v) i) ≤
      6 * E₀ := by
  unfold rowCost
  rw [average_sum (weights S) (fun j v => |log ((md v).ab (u i j)) - U i v + V j v|)]
  exact (sum_le_sum (s := univ) (fun j _ => err i j)).trans_eq (by
    simp [J, nsmul_eq_mul])

omit [NumberField K] in
private lemma projective_local {x a b : K} {v : AbsoluteValue K ℝ} {c : ℝ}
    (eq : x^2 = a / b) (ha : a ≠ 0) (hb : b ≠ 0)
    (hla : log (v a) ≤ c) (hlb : log (v b) ≤ c) :
    log⁺ (v (x^2)) ≤ c - log (v b) := by
  change max 0 (log (v (x^2))) ≤ _
  rw [eq,map_div₀,log_div (v.pos ha).ne' (v.pos hb).ne']
  exact max_le (sub_nonneg.mpr hlb) (sub_le_sub hla le_rfl)

/-- Height estimate with the factorial loss paid only once. This also works if
some selected row indices repeat. The errors are only assumed after averaging. -/
theorem determinant_height (D : RatioMinors u) (hu : ∀ i j, u i j ≠ 0)
    (hc : ∀ i j, Covers S (u i j))
    (err : ∀ i j, (weights S).E (fun v =>
      |log ((md v).ab (u i j)) - U i v + V j v|) ≤ E₀) :
    2 * h (u D.i D.j) ≤ 76 + D.s.card * (6 * E₀) := by
  let cost (l : D.s) (v : Index K) :=
    rowCost (md v).ab u (fun t => U t v) (fun j => V j v) (D.rows l)
  let budget (v : Index K) := arch 76 v + ∑ l, cost l v
  have hb : (weights S).E budget ≤ 76 + D.s.card * (6 * E₀) := by
    unfold budget
    rw [Mass.add, archAverage, average_sum _ cost]
    apply add_le_add le_rfl
    refine (sum_le_sum (s := univ) (fun l _ => average_row (D.rows l) err)).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  have hcov : Covers S (u D.i D.j ^ 2) := by
    intro w hw
    change w.val (_ ^ 2) = _
    rw [map_pow,show w.val (u D.i D.j) = 1 from hc D.i D.j w hw,one_pow]
  have bound (v : Index K) :
      log⁺ ((md v).ab (u D.i D.j ^ 2)) ≤ budget v - log ((md v).ab D.B.det) :=
    projective_local D.square D.hnA D.hnB
      (determinant_local D D.A D.entryA D.hnA hu v (fun i => U i v) (fun j => V j v))
      (determinant_local D D.B D.entryB D.hnB hu v (fun i => U i v) (fun j => V j v))
  have hsq : h (u D.i D.j ^ 2) = 2 * h (u D.i D.j) := by
    unfold h
    rw [Height.logHeight₁_pow, Nat.cast_ofNat, mul_div_assoc]
  have ht := (weights S).mono bound
  rw [normalizedHeight _ hcov, hsq, Mass.sub] at ht
  exact ht.trans ((sub_le_self _ (determinant_product D hu hc)).trans hb)

theorem determinant_entry (D : RatioMinors u) (hu : ∀ i j, u i j ≠ 0)
    (hc : ∀ i j, Covers S (u i j))
    (err : ∀ i j, (weights S).E (fun v =>
      |log ((md v).ab (u i j)) - U i v + V j v|) ≤ E₀) :
    h (u D.i D.j) ≤ 38 + 90 * E₀ := by
  have he : 0 ≤ E₀ := ((weights S).nn (fun _ => abs_nonneg _)).trans (err D.i D.j)
  have small : (D.s.card : ℝ) ≤ 30 := by exact_mod_cast D.small
  linarith only [determinant_height D hu hc err, mul_le_mul_of_nonneg_right small he]

end RichCircles.Quant
end
