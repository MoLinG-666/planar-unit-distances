module

public import RichCircles.Chords

/-! Extract skew symmetry and the annihilation equation from independent
root choices. Only flips of one and two coordinates are actually used. -/
@[expose] public section
namespace RichCircles
noncomputable section
open Finset

variable {K I : Type*} [Field K]

def flip (x : J → K) (j k : J) := if k = j then (x k)⁻¹ else x k

def ratioForm (c : J → J → K) (x : J → K) :=
  ∑ a, ∑ b, c a b * (x a / x b)

/-- Independent root choices, proved in IndependentRoots.lean.
For each fixed relation valid on all rows, the relation must remain true
when we invert any selection of the six entries on any one row. -/
def Stable (u : I → J → K) : Prop :=
  ∀ c : J → J → K, (∀ a, c a a = 0) → (∀ i, ratioForm c (u i) = 0) →
    ∀ i (x : J → K), (∀ a, x a = u i a ∨ x a = (u i a)⁻¹) → ratioForm c x = 0

def firstPart (c : J → J → K) (x : J → K) (j : J) :=
  ∑ k, (c j k * (x k)⁻¹ - c k j * x k)

/-- Difference of a relation and its jth flip. -/
lemma oneFlip (c : J → J → K) (x : J → K) (j : J) (hd : c j j = 0) :
    ratioForm c x - ratioForm c (flip x j) = (x j - (x j)⁻¹) * firstPart c x j := by
  let r (a b : J) := if a = j then (x j - (x j)⁻¹) * (c j b * (x b)⁻¹) else 0
  let s (a b : J) := if b = j then (x j - (x j)⁻¹) * (c a j * x a) else 0
  have diff (a b : J) :
      c a b * (x a / x b) - c a b * (flip x j a / flip x j b) = r a b - s a b := by
    by_cases ha : a = j <;> by_cases hb : b = j <;>
      simp [ha,hb,flip,r,s,hd,div_eq_mul_inv] <;> ring
  unfold ratioForm firstPart
  rw [← sum_sub_distrib]
  simp_rw [← sum_sub_distrib, diff, sum_sub_distrib]
  have hr : (∑ a, ∑ b, r a b) = ∑ b, (x j - (x j)⁻¹) * (c j b * (x b)⁻¹) := by
    rw [sum_comm]
    simp [r]
  have hs : (∑ a, ∑ b, s a b) = ∑ a, (x j - (x j)⁻¹) * (c a j * x a) := by
    simp [s]
  rw [hr,hs,mul_sub,mul_sum,mul_sum]

lemma twoFlip (c : J → J → K) (x : J → K) (j k : J) :
    firstPart c x j - firstPart c (flip x k) j =
      -(c j k + c k j) * (x k - (x k)⁻¹) := by
  unfold firstPart
  rw [← sum_sub_distrib, sum_eq_single k]
  · simp [flip]
    ring
  · intro a _ hne
    simp [flip,hne]
  · simp

theorem skewFromFlips {u : I → J → K} (stable : Stable u)
    (sep : ∀ j k, ∃ i, u i j ≠ (u i j)⁻¹ ∧ u i k ≠ (u i k)⁻¹)
    (c : J → J → K) (hd : ∀ j, c j j = 0) (rel : ∀ i, ratioForm c (u i) = 0) :
    ∀ j k, c j k = -c k j := by
  intro j k
  by_cases he : j = k
  · simp [he,hd]
  obtain ⟨i,hj,hk⟩ := sep j k
  have first (x : J → K) (hx : ∀ a, x a = u i a ∨ x a = (u i a)⁻¹)
      (hfix : x j = u i j) : firstPart c x j = 0 := by
    have fx : ∀ a, flip x j a = u i a ∨ flip x j a = (u i a)⁻¹ := by
      intro a
      by_cases ha : a = j
      · exact Or.inr (by simp [flip,ha,hfix])
      · simpa [flip,ha] using hx a
    have hh := oneFlip c x j (hd j)
    rw [stable c hd rel i x hx, stable c hd rel i _ fx, sub_self, hfix] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (sub_ne_zero.mpr hj)
  have fh : ∀ a, flip (u i) k a = u i a ∨ flip (u i) k a = (u i a)⁻¹ := by
    intro a
    by_cases ha : a = k <;> simp [flip,ha]
  have hh := twoFlip c (u i) j k
  rw [first (u i) (fun _ => Or.inl rfl) rfl,
      first _ fh (by simp [flip,he]), sub_self] at hh
  exact eq_neg_of_add_eq_zero_left
    (neg_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_right (sub_ne_zero.mpr hk)))

lemma annihilateAway {u : I → J → K} (stable : Stable u)
    (c : J → J → K) (hd : ∀ j, c j j = 0) (rel : ∀ i, ratioForm c (u i) = 0)
    (sk : ∀ j k, c j k = -c k j) (i : I) (j : J) (hj : u i j ≠ (u i j)⁻¹) :
    ∑ k, c j k * (u i k + (u i k)⁻¹) = 0 := by
  have hh := oneFlip c (u i) j (hd j)
  have hf := stable c hd rel i (flip (u i) j) (by
    intro a
    by_cases ha : a = j <;> simp [flip,ha])
  rw [rel i, hf, sub_self] at hh
  refine Eq.trans ?_ ((mul_eq_zero.mp hh.symm).resolve_left (sub_ne_zero.mpr hj))
  unfold firstPart
  apply sum_congr rfl
  intro a _
  rw [sk a j]
  ring

end
end RichCircles
