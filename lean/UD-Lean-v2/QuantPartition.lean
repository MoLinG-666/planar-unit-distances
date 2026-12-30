module
public import QuantPartitionPiece
public import QuantPartitionScale
public import QuantSample

/-!
# Counting incidences using a cutting and the rich-circle estimate

The sweep decomposition in the five QuantPartition modules adapted from
OpenAI uses planar cuts sampled among the given circles. Its logarithmic
cost is explicit. This gives an alternative to the polynomial bisection
argument of Section 12 and does not assume a partition theorem.
-/
@[expose] public section
noncomputable section
namespace RichCircles.Quant
open Finset
open OAI.PlanarUnitDistances.CircleCutting OAI.PlanarUnitDistances.CircleIncidence
open scoped Classical

private abbrev xy : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

private lemma complex_inc (P Q : Finset Plane) :
    incidences P Q =
    ∑ q ∈ Q.image xy.symm, (((P.image xy.symm).filter fun p => dist p q = 1).card : ℝ) := by
  rw [incidences, sum_image xy.symm.injective.injOn]
  refine sum_congr rfl fun q _ => ?_
  rw [degree_sum]
  have hc := sum_image (s := P) (g := xy.symm) (xy.symm.injective.injOn)
    (f := fun p : ℂ => if dist p (xy.symm q) = 1 then (1 : ℝ) else 0)
  simp only [LinearIsometryEquiv.dist_map] at hc
  rw [←hc, sum_boole]

private lemma plane_piece {B δ C : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hM : ∀ (P Q : Finset ℂ) (k : ℕ), 2 ≤ k → (k : ℝ) ≤ (P.card : ℝ) ^ δ →
      (∀ q ∈ Q, Rich P k q) → (Q.card : ℝ) * (k : ℝ) ^ B ≤ C * (P.card : ℝ) ^ 2)
    (F G : Finset Plane) {k : ℕ} (hk : 2 ≤ k) {s q : ℝ}
    (hF : (F.card : ℝ) ≤ s) (hG : (G.card : ℝ) ≤ q)
    (hs : (k : ℝ) ^ (1 / δ + B - 2) ≤ s) :
    incidences F G ≤ q * k + (6*C+4)*s^2/(k : ℝ)^(B-1) := by
  have hP : ((F.image xy.symm).card : ℝ) ≤ s := by
    rwa [card_image_of_injective _ xy.symm.injective]
  have hQ : ((G.image xy.symm).card : ℝ) ≤ q := by
    rwa [card_image_of_injective _ xy.symm.injective]
  rw [complex_inc]
  have ht := rich_sum hC hδ hM (F.image xy.symm) (G.image xy.symm) hk hP hs
  have hl : (∑ _ ∈ G.image xy.symm, (k : ℝ)) ≤ q * k := by
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hQ (by positivity)
  apply le_trans _ (add_le_add hl ht)
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  split
  · exact le_add_of_nonneg_left (by positivity)
  next ha =>
    rw [add_zero]
    unfold Rich at ha
    exact Nat.cast_le.mpr (not_le.mp ha).le

/-- Explicit global incidence estimate before balancing the richness threshold
and the cutting parameter. The left side counts each unordered unit pair twice. -/
theorem plane_count {B δ C : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hM : ∀ (P Q : Finset ℂ) (k : ℕ), 2 ≤ k → (k : ℝ) ≤ (P.card : ℝ) ^ δ →
      (∀ q ∈ Q, Rich P k q) → (Q.card : ℝ) * (k : ℝ) ^ B ≤ C * (P.card : ℝ) ^ 2)
    (P : Finset ℂ) {k D : ℕ} (hk : 2 ≤ k) (hD : 1 ≤ D)
    (hcnt : (D : ℝ)^2 ≤ (P.card : ℝ))
    (hsize : (k : ℝ) ^ (1 / δ + B - 2) ≤ (P.card : ℝ) / (D : ℝ)^2) :
    (∑ q ∈ P, ((P.filter fun p => dist p q = 1).card : ℝ)) ≤
      (planeLog P.card)^2 * (300*(k : ℝ)*P.card*D +
        300*(6*C+4)*(P.card : ℝ)^2/((D : ℝ)^2*(k : ℝ)^(B-1))) := by
  have hd : 1 ≤ (D : ℝ) := by exact_mod_cast hD
  have hd' : 0 < (D : ℝ) := zero_lt_one.trans_le hd
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hNP : 0 < (P.card : ℝ) := lt_of_lt_of_le (by positivity) hcnt
  obtain ⟨hfl, hbud⟩ := floor_budget hd hcnt
  let Q := P.image xy
  have hQ : Q.card = P.card := card_image_of_injective _ xy.injective
  have hback : Q.image xy.symm = P := by simp [Q, image_image]
  have hne : Q.Nonempty := card_pos.mp (hQ.symm ▸ (Nat.cast_pos.mp hNP))
  obtain ⟨F,_,G,_,hF,hG,hI⟩ := exists_incidence_piece Q Q hne hd' hfl
  rw [hQ] at hG hI
  have hF' : (F.card : ℝ) ≤ (P.card : ℝ) / (D : ℝ)^2 :=
    le_trans (Nat.cast_le.mpr hF) (Nat.floor_le (by positivity))
  have hx := plane_piece hC hδ hM F G hk hF' hG hsize
  have hL : 0 ≤ cuttingLog P.card := by
    have h := planeLog_one_le P.card
    unfold planeLog at h
    unfold cuttingLog
    linarith
  have hEq := complex_inc Q Q
  rw [hback] at hEq
  rw [←hEq]
  exact hI.trans (cutting_budget hd hNP.le hk' (by positivity)
    (by positivity) hL hbud (incidences_nonneg F G) hx)

end RichCircles.Quant
end
