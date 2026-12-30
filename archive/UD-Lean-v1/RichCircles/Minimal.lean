module

public import RichCircles.SixAnchors

/-! Extracting the required row from a minimal dependence on normalized columns.
IndependentRoots.lean proves the relation law used in this module. -/
@[expose] public section
namespace RichCircles
noncomputable section
variable {K I : Type*} [Field K]

/-- A nonzero dependence supported on off-diagonal columns and minimal
under strict inclusion of its support. The row set I can be arbitrary. -/
structure Minimal (u : I → J → K) (v : J → K) (d : J → J → K) : Prop where
  diag : ∀ a, d a a = 0
  nonzero : ∃ a b, d a b ≠ 0
  relation : ∀ i, ∑ a, ∑ b, d a b * rect (u i) v a b = 0
  minimal : ∀ e : J → J → K, (∀ a b, d a b = 0 → e a b = 0) →
    (∃ a b, d a b ≠ 0 ∧ e a b = 0) →
    (∀ i, ∑ a, ∑ b, e a b * rect (u i) v a b = 0) →
    ∀ a b, e a b = 0

/-- The conclusion of the sign-product and radical argument,
restricted to the measured rows and to coefficients in K. -/
def RelationLaw (u : I → J → K) : Prop :=
  ∀ c : J → J → K, (∀ a, c a a = 0) →
    (∀ i, ∑ a, ∑ b, c a b * (u i a / u i b) = 0) →
    (∀ a b, c a b = -c b a) ∧ (∀ i a, ∑ b, c a b * (u i b + (u i b)⁻¹) = 0)

/-- If a reversed edge is present, the outgoing terms form a proper part.
Minimality forces their sum to be nonzero somewhere. -/
theorem witnessRow {u : I → J → K} {v : J → K} {d : J → J → K}
    (m : Minimal u v d) {j k : J} (hjk : d j k ≠ 0) (hkj : d k j ≠ 0) :
    ∃ i, outSum d (u i) v j ≠ 0 := by
  classical
  have hne : k ≠ j := by
    intro he
    exact hjk (he ▸ m.diag k)
  let e : J → J → K := fun a b => if a = j then d a b else 0
  by_contra hn
  have sub : ∀ a b, d a b = 0 → e a b = 0 := by
    intro a b hab
    simp [e, hab]
  have proper : ∃ a b, d a b ≠ 0 ∧ e a b = 0 :=
    ⟨k, j, hkj, by simp [e, hne]⟩
  have rel : ∀ i, ∑ a, ∑ b, e a b * rect (u i) v a b = 0 := by
    intro i
    rw [Finset.sum_eq_single j]
    · have hzero : outSum d (u i) v j = 0 := by
        by_contra hnz
        exact hn ⟨i, hnz⟩
      simpa only [e, ite_true, outSum] using hzero
    · intro a _ ha
      simp [e, ha]
    · simp
  exact hjk (by simpa [e] using m.minimal e sub proper rel j k)

/-- From a minimal dependence, the relation law, and the two height bounds,
obtain a small entry. No prior choice of a nonzero outgoing sum is required. -/
theorem smallEntry [NumberField K] {u : I → J → K} {v : J → K} {d : J → J → K}
    {D H : ℝ} (m : Minimal u v d) (law : RelationLaw u)
    (hu : ∀ i j, u i j ≠ 0) (hv : ∀ j, v j ≠ 0)
    (hd : ∀ a b, h (d a b) ≤ D) (ht : ∀ i a b, h (rect (u i) v a b) ≤ H) :
    ∃ i j, h (u i j) ≤ Real.log 6 + 6 * (D + H) := by
  have diag : ∀ a, coeff d v a a = 0 := by
    intro a
    simp [coeff, m.diag a]
  have rel : ∀ i, ∑ a, ∑ b, coeff d v a b * (u i a / u i b) = 0 := by
    intro i
    simpa only [undo] using m.relation i
  obtain ⟨sk, an⟩ := law _ diag rel
  obtain ⟨j, k, hjk⟩ := m.nonzero
  have hc : coeff d v j k ≠ 0 := div_ne_zero hjk (div_ne_zero (hv j) (hv k))
  have hkj : d k j ≠ 0 := by
    intro he
    apply hc
    rw [sk j k]
    simp [coeff, he]
  obtain ⟨i, ha⟩ := witnessRow m hjk hkj
  exact ⟨i, j, entryBound d (u i) v j D H (hu i j) (fun b => sk b j)
    (an i j) ha hd (ht i)⟩

end
end RichCircles

namespace RichCircles

/-- Finite form of the last contradiction. C bounds the coefficient heights
by C (1 + H), with H = 2 ε S. The number field and row type are arbitrary.
The two numerical thresholds are sufficient, with no attempt at sharpness. -/
theorem noTable {K I : Type*} [Field K] [NumberField K]
    {u : I → J → K} {v : J → K} {d : J → J → K} {S ε C : ℝ}
    (m : Minimal u v d) (law : RelationLaw u)
    (hu : ∀ i j, u i j ≠ 0) (hv : ∀ j, v j ≠ 0)
    (hd : ∀ a b, h (d a b) ≤ C * (1 + 2 * ε * S))
    (ht : ∀ i a b, h (rect (u i) v a b) ≤ 2 * ε * S)
    (large : ∀ i j, S / 4 ≤ h (u i j))
    (pos : 0 < S) (scale : 8 * (Real.log 6 + 6 * C) < S)
    (accuracy : 96 * (C + 1) * ε ≤ 1) : False := by
  obtain ⟨i, j, ub⟩ := smallEntry m law hu hv hd ht
  have he := mul_le_mul_of_nonneg_right accuracy pos.le
  linarith only [he, scale, large i j, ub]

end RichCircles
