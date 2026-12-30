module
public import RichCircles.ShortRelation
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
A minimal column dependence gives a pair of determinants on exactly its support.
The argument chooses rows one at a time while keeping a nonsingular completion.
In particular, the last row can be varied without changing the proportionality
factor between its determinant and its pairing with the dependence.
-/
@[expose] public section
noncomputable section
namespace RichCircles.Quant
open Finset
open scoped Matrix

variable {K L I : Type*} [Field K] [Fintype L] [DecidableEq L]

private lemma row_expansion (M : Matrix L L K) (j : L) (x : L → K) :
    (M.updateRow j x).det = ∑ l, M.transpose.adjugate j l * x l := by
  rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec]
  rfl

/-- The non-distinguished rows can be filled in any order. -/
private lemma select_rows (r : I → L → K) (c : L)
    (minimal : ∀ e : L → K, e c = 0 → (∀ i, ∑ l, e l * r i l = 0) → ∀ l, e l = 0)
    (s : Finset L) (hs : c ∉ s) :
    ∃ M : Matrix L L K, M.det ≠ 0 ∧ M c = (1 : Matrix L L K) c ∧
      ∀ j ∈ s, ∃ i, M j = r i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, rfl, by simp⟩
  | @insert j s hj ih =>
    have hcj : c ≠ j := fun h => hs (h ▸ mem_insert_self _ _)
    obtain ⟨M,hn,hm,hr⟩ := ih (fun h => hs (mem_insert_of_mem h))
    have step : ∃ i, (M.updateRow j (r i)).det ≠ 0 := by
      by_contra! h
      let e := M.transpose.adjugate j
      have he : e c = 0 := by
        have hdup := Matrix.det_updateRow_eq_zero (M := M) hcj
        rw [row_expansion, hm] at hdup
        simpa [e, Matrix.one_apply] using hdup
      have hz := minimal e he fun i => (row_expansion M j (r i)).symm.trans (h i)
      apply hn
      calc
        M.det = (M.updateRow j (M j)).det := by rw [Matrix.updateRow_eq_self]
        _ = ∑ l, e l * M j l := row_expansion M j (M j)
        _ = 0 := by simp [hz]
    obtain ⟨i,hi⟩ := step
    refine ⟨_, hi, (Matrix.updateRow_ne hcj).trans hm, ?_⟩
    intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · exact ⟨i, Matrix.updateRow_self⟩
    · rw [Matrix.updateRow_ne (show k ≠ j from fun h => hj (h ▸ hk))]
      exact hr k hk

/-- The cofactor row must be a fixed nonzero multiple of the given dependence.
The scalar is common to both masked rows used in the height estimate. -/
theorem determinant_completion (r : I → L → K) (c : L) (d : L → K) (hc : d c ≠ 0)
    (rel : ∀ i, ∑ l, d l * r i l = 0)
    (minimal : ∀ e : L → K, e c = 0 → (∀ i, ∑ l, e l * r i l = 0) → ∀ l, e l = 0) :
    ∃ (M : Matrix L L K) (a : K), a ≠ 0 ∧ (∀ j, j ≠ c → ∃ i, M j = r i) ∧
      ∀ x, (M.updateRow c x).det = a * ∑ l, d l * x l := by
  obtain ⟨M,hn,_,hr⟩ := select_rows r c minimal (univ.erase c) (notMem_erase _ _)
  have rows : ∀ j, j ≠ c → ∃ i, M j = r i :=
    fun j h => hr j (mem_erase.mpr ⟨h,mem_univ _⟩)
  let f := M.transpose.adjugate c
  let a := f c / d c
  have he : ∀ l, f l - a * d l = 0 := by
    apply minimal (fun l => f l - a * d l) (sub_eq_zero.mpr (div_mul_cancel₀ (f c) hc).symm)
    intro i
    have hf : ∑ l, f l * r i l = 0 := by
      have hz : ∀ j, (M.updateRow c (r i)) j ⬝ᵥ d = 0 := by
        intro j
        have hd (t : I) : r t ⬝ᵥ d = 0 := by rw [dotProduct_comm]; exact rel t
        by_cases hj : j = c
        · subst j
          rw [Matrix.updateRow_self]
          exact hd i
        · obtain ⟨t,ht⟩ := rows j hj
          rw [Matrix.updateRow_ne hj, ht]
          exact hd t
      have det0 : (M.updateRow c (r i)).det = 0 :=
        Matrix.exists_mulVec_eq_zero_iff.mp ⟨d, fun z => hc (congrFun z c), funext hz⟩
      exact (row_expansion M c _).symm.trans det0
    simp only [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, rel, hf, mul_zero, sub_self]
  have formula : ∀ x, (M.updateRow c x).det = a * ∑ l, d l * x l := by
    intro x
    rw [row_expansion, mul_sum]
    exact sum_congr rfl fun l _ => by
      change f l * x l = _
      rw [sub_eq_zero.mp (he l), mul_assoc]
  refine ⟨M, a, ?_, rows, formula⟩
  intro ha
  have h := formula (M c)
  rw [Matrix.updateRow_eq_self, ha, zero_mul] at h
  exact hn h

end RichCircles.Quant
end
