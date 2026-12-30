/-
Adapted from OpenAI, openai/math, lean/OAI/Geometry/UnitDistances/Sampling.lean,
tree at https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15
Apache License 2.0 (see QuantPartition-LICENSE.txt).
Changes: limited imports and prerequisite declarations, split into modules,
removed unrelated results and ported to Lean 4.37.1.
-/
module
public import QuantPartitionRandom

@[expose] public section
namespace OAI

namespace PlanarUnitDistances.CircleIncidence
open Finset Classical
open CircleCutting

noncomputable def degree (P : Finset Plane) (q : Plane) : ℝ :=
  ((P.filter (fun p => dist p q=1)).card : ℝ)

noncomputable def incidences (P Q : Finset Plane) : ℝ := ∑ q ∈ Q, degree P q

lemma degree_sum (P : Finset Plane) (q : Plane) :
    degree P q = ∑ p ∈ P, if dist p q=1 then (1 : ℝ) else 0 := by
  simp [degree,Finset.sum_boole]

lemma degree_nonneg (P : Finset Plane) (q : Plane) : 0 ≤ degree P q := Nat.cast_nonneg _

lemma incidences_nonneg (P Q : Finset Plane) : 0  ≤  incidences P Q :=
  Finset.sum_nonneg (fun q _ => degree_nonneg P q)

lemma incidences_comm (P Q : Finset Plane) : incidences P Q=incidences Q P := by
  unfold incidences
  simp_rw [degree_sum]
  rw [Finset.sum_comm]
  simp only [dist_comm]

lemma degree_le (P : Finset Plane) (q : Plane) : degree P q ≤ P.card :=
  Nat.cast_le.mpr (Finset.card_filter_le _ _)

lemma incidences_le (P Q : Finset Plane) : incidences P Q ≤ (P.card : ℝ)*Q.card := by
  apply (Finset.sum_le_sum (fun q _ => degree_le P q)).trans_eq
  simp [mul_comm]


lemma degree_mono {P P' : Finset Plane} (h : P ⊆ P') (q : Plane) : degree P q ≤ degree P' q := by
  apply Nat.cast_le.mpr
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma incidences_mono_left {P P' : Finset Plane} (h : P ⊆ P') (Q : Finset Plane) :
    incidences P Q  ≤  incidences P' Q :=
  Finset.sum_le_sum (fun q _ => degree_mono h q)

lemma incidences_mono_right (P : Finset Plane) {Q Q' : Finset Plane} (h : Q ⊆ Q') :
    incidences P Q  ≤  incidences P Q' :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun q _ _ => degree_nonneg P q)

lemma incidences_filter_split (P Q : Finset Plane) (A : Plane → Prop) :
    incidences P Q=incidences (P.filter A) Q+incidences (P.filter (fun p => ¬ A p)) Q := by
  rw [incidences_comm P Q,incidences_comm (P.filter A) Q,
    incidences_comm (P.filter (fun p => ¬ A p)) Q]
  exact (Finset.sum_filter_add_sum_filter_not P A (degree Q)).symm

noncomputable def retained (P T : Finset Plane) : Finset Plane :=
  P.filter (fun p => ∀ c ∈ T, dist p c≠1)

noncomputable def deleted (P T : Finset Plane) : Finset Plane :=
  P.filter (fun p => ∃ c ∈ T, dist p c=1)

lemma incidence_deletion_split (P Q T : Finset Plane) :
    incidences P Q=incidences (retained P T) Q+incidences (deleted P T) Q := by
  rw [incidences_filter_split P Q (fun p => ∀ c ∈ T, dist p c≠1)]
  congr 1
  · apply congrArg (fun S => incidences S Q)
    ext p
    simp only [Finset.mem_filter,retained]
  · apply congrArg (fun S => incidences S Q)
    ext p
    simp only [Finset.mem_filter,deleted,not_forall,not_not,exists_prop]

lemma deleted_degree_le (P T : Finset Plane) (q : Plane) (hq : q ∉ T) :
    degree (deleted P T) q  ≤  2*T.card := by
  let B (c : Plane) := P.filter (fun p => dist p c=1 ∧ dist p q=1)
  have hsub : (deleted P T).filter (fun p => dist p q=1) ⊆ T.biUnion B := by
    intro p hp
    obtain ⟨hp,hpq⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp,c,hc,hpc⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_filter.mpr ⟨hp,hpc,hpq⟩⟩
  have hc (c : Plane) (hmem : c ∈ T) : (B c).card ≤ 2 :=
    circle_intersection_card c q (fun he => hq (he ▸ hmem)) (B c)
      (fun p hp => (Finset.mem_filter.mp hp).2)
  have hh : ((deleted P T).filter (fun p => dist p q=1)).card  ≤  ∑ _c ∈ T, (2 : ℕ) :=
    (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum hc))
  have hsum : (∑ _c ∈ T, (2 : ℕ))=2*T.card := by simp [mul_comm]
  rw [hsum] at hh
  unfold degree
  exact_mod_cast hh

lemma deleted_incidence_le (P Q T : Finset Plane) (hT : T ⊆ Q) :
    incidences (deleted P T) Q  ≤  incidences P T+2*(T.card : ℝ)*Q.card := by
  have he : incidences (deleted P T) Q = incidences (deleted P T) T+
      incidences (deleted P T) (Q \ T) := by
    unfold incidences
    have hh := Finset.sum_sdiff (f := degree (deleted P T)) hT
    linarith
  rw [he]
  have hT' : incidences (deleted P T) T  ≤  incidences P T :=
    incidences_mono_left (Finset.filter_subset _ _) T
  have hrest : incidences (deleted P T) (Q \ T)  ≤  2*(T.card : ℝ)*Q.card := by
    apply (Finset.sum_le_sum (fun q hq => deleted_degree_le P T q (Finset.mem_sdiff.mp hq).2)).trans
    simp only [Finset.sum_const,nsmul_eq_mul]
    have hh : ((Q \ T).card : ℝ) ≤ (Q.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
    have hn : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
    nlinarith
  exact add_le_add hT' hrest

lemma incidence_in_region (P Q : Finset Plane) (U : Set Plane) (hP : ∀ p ∈ P, p ∈ U) :
    incidences P Q=incidences P (conflicts Q U) := by
  apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
  intro q hq hnot
  unfold degree
  have he : P.filter (fun p => dist p q=1)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp,hpq⟩ := Finset.mem_filter.mp hp
    exact hnot (Finset.mem_filter.mpr ⟨hq,p,hP p hp,hpq⟩)
  rw [he,Finset.card_empty,Nat.cast_zero]

lemma incidence_partition {P Q : Finset Plane} {D : Finset (Set Plane)} (a : Plane → Set Plane)
    (ha : ∀ p ∈ P, a p ∈ D) :
    (∑ U ∈ D, incidences (P.filter (fun p => a p=U)) Q)=incidences P Q := by
  rw [incidences_comm P Q]
  have h (U : Set Plane) : incidences (P.filter (fun p => a p=U)) Q =
      ∑ p ∈ P.filter (fun p => a p=U), degree Q p := incidences_comm _ _
  simp_rw [h]
  exact Finset.sum_fiberwise_of_maps_to ha (degree Q)




end PlanarUnitDistances.CircleIncidence

namespace PlanarUnitDistances.FiniteTruncation
open Finset Classical

theorem weighted_subset {α : Type*} (s : Finset α) (w : α → ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) {B : ℕ} (hB : 0<B) :
    ∃ t ⊆ s, t.card ≤ B ∧
      (∑ a ∈ s, w a) ≤ (1+(s.card : ℝ)/B)*(∑ a ∈ t, w a) := by
  classical
  revert hw
  refine Finset.strongInductionOn s ?_
  intro s ih hw
  have hBn : (0 : ℝ)<B := Nat.cast_pos.mpr hB
  by_cases hs : s.card ≤ B
  · refine ⟨s,Finset.Subset.refl _,hs,?_⟩
    have hn : 0 ≤ ∑ a ∈ s, w a := Finset.sum_nonneg hw
    have hc : 0 ≤ (s.card : ℝ)/B := by positivity
    nlinarith
  · obtain ⟨t,ht,htB⟩ := Finset.exists_subset_card_eq (le_of_not_ge hs)
    have htpos : t.Nonempty := Finset.card_pos.mp (by omega)
    have hss : s \ t ⊂ s := Finset.sdiff_ssubset ht htpos
    obtain ⟨u,hu,huB,huW⟩ := ih (s \ t) hss (fun a ha => hw a (Finset.mem_sdiff.mp ha).1)
    have hc : ((s \ t).card : ℝ)+(t.card : ℝ)=(s.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card ht
    have hsum : (∑ a ∈ s \ t, w a)+(∑ a ∈ t, w a)=∑ a ∈ s, w a :=
      Finset.sum_sdiff ht
    have htW : 0 ≤ ∑ a ∈ t, w a := Finset.sum_nonneg (fun a ha => hw a (ht ha))
    have huWn : 0 ≤ ∑ a ∈ u, w a :=
      Finset.sum_nonneg (fun a ha => hw a (Finset.mem_sdiff.mp (hu ha)).1)
    have hco : 0 ≤ 1+((s \ t).card : ℝ)/B := by positivity
    have he : 2+((s \ t).card : ℝ)/B=1+(s.card : ℝ)/B := by
      rw [htB] at hc
      field_simp
      linarith
    rcases le_total (∑ a ∈ u, w a) (∑ a ∈ t, w a) with h|h
    · refine ⟨t,ht,htB.le,?_⟩
      have hz := huW.trans (mul_le_mul_of_nonneg_left h hco)
      rw [← he]
      nlinarith
    · refine ⟨u,hu.trans Finset.sdiff_subset,huB,?_⟩
      rw [← he]
      nlinarith

end PlanarUnitDistances.FiniteTruncation

namespace PlanarUnitDistances.CircleIncidence
open Finset Classical CircleCutting

lemma dense_region_subset (P Q : Finset Plane) (hP : P.Nonempty)
    (D : Finset (Set Plane)) {b : ℝ} {B : ℕ} (hB : 0<B)
    (hconf : ∀ U ∈ D, ((conflicts Q U).card : ℝ) ≤ b)
    (hcover : ∀ p ∈ P, ∃ U ∈ D, p ∈ U) :
    ∃ F ⊆ P, ∃ G ⊆ Q, F.card ≤ B ∧ (G.card : ℝ) ≤ b ∧
      incidences P Q ≤ ((D.card : ℝ)+(P.card : ℝ)/B)*incidences F G := by
  choose a ham hamem using hcover
  let f (p : Plane) : Set Plane := if hp : p ∈ P then a p hp else ∅
  have hf (p : Plane) (hp : p ∈ P) : f p ∈ D ∧ p ∈ f p := by
    simpa only [f,dite_eq_left hp] using And.intro (ham p hp) (hamem p hp)
  let A (U : Set Plane) := P.filter (fun p => f p=U)
  have hA (U : Set Plane) : ∀ p ∈ A U, p ∈ U := by
    intro p hp
    obtain ⟨hp,hpU⟩ := Finset.mem_filter.mp hp
    exact hpU ▸ (hf p hp).2
  have hs (U : Set Plane) : ∃ t ⊆ A U, t.card ≤ B ∧
      incidences (A U) Q ≤ (1+((A U).card : ℝ)/B)*incidences t Q := by
    obtain ⟨t,ht,htB,htW⟩ := FiniteTruncation.weighted_subset (A U) (degree Q)
      (fun p _ => degree_nonneg Q p) hB
    refine ⟨t,ht,htB,?_⟩
    rw [incidences_comm (A U) Q,incidences_comm t Q]
    exact htW
  choose t ht htB htW using hs
  have hD : D.Nonempty := by
    obtain ⟨p,hp⟩ := hP
    exact ⟨f p,(hf p hp).1⟩
  obtain ⟨U,hU,hmax⟩ := Finset.exists_max_image D (fun U => incidences (t U) Q) hD
  refine ⟨t U,(ht U).trans (Finset.filter_subset _ _),conflicts Q U,
    Finset.filter_subset _ _,htB U,hconf U hU,?_⟩
  rw [← incidence_in_region (t U) Q U (fun p hp => hA U p (ht U hp))]
  have hsum : ∑ V ∈ D, ((A V).card : ℝ)=(P.card : ℝ) := by
    have hh := Finset.sum_fiberwise_of_maps_to (fun p hp => (hf p hp).1) (fun _ : Plane => (1 : ℝ))
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using hh
  have hh (V : Set Plane) (hV : V ∈ D) : incidences (A V) Q ≤
      (1+((A V).card : ℝ)/B)*incidences (t U) Q :=
    (htW V).trans (mul_le_mul_of_nonneg_left (hmax V hV) (by positivity))
  rw [← incidence_partition f (fun p hp => (hf p hp).1)]
  apply (Finset.sum_le_sum hh).trans_eq
  rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.sum_div,hsum]
  simp

lemma deleted_incidence_trivial (P Q T : Finset Plane) (hT : T ⊆ Q) :
    incidences (deleted P T) Q ≤ (T.card : ℝ)*((P.card : ℝ)+2*Q.card) := by
  have hd := deleted_incidence_le P Q T hT
  have ht := incidences_le P T
  nlinarith

theorem exists_incidence_piece (P Q : Finset Plane) (hQ : Q.Nonempty)
    {R : ℝ} (hR : 0<R) {B : ℕ} (hB : 0<B) :
    ∃ F ⊆ P, ∃ G ⊆ Q, F.card ≤ B ∧ (G.card : ℝ) ≤ (Q.card : ℝ)/R ∧
      incidences P Q ≤ (R*cuttingLog Q.card+1)*((P.card : ℝ)+2*Q.card)+
        (43*(1+(R*cuttingLog Q.card+1)^2)+(P.card : ℝ)/B)*incidences F G := by
  obtain ⟨s,T,D,hs,hT,hTs,_,hD,hconf,hcover⟩ :=
    cutting_with_cost P Q hQ (degree P) (fun q _ => degree_nonneg P q) hR
  have hsn : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hTl : (T.card : ℝ) ≤ R*cuttingLog Q.card+1 := (Nat.cast_le.mpr hTs).trans hs
  have hrl : 0 ≤ R*cuttingLog Q.card+1 := hsn.trans hs
  have hdel : incidences (deleted P T) Q ≤
      (R*cuttingLog Q.card+1)*((P.card : ℝ)+2*Q.card) :=
    (deleted_incidence_trivial P Q T hT).trans
      (mul_le_mul_of_nonneg_right hTl (by positivity))
  have hrP : ((retained P T).card : ℝ) ≤ (P.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_filter_le _ _)
  have hDc : (D.card : ℝ) ≤ 43*(1+(R*cuttingLog Q.card+1)^2) := by
    have hh : (D.card : ℝ) ≤ 43*(1+(s : ℝ)^2) := by exact_mod_cast hD
    have hh' := (sq_le_sq₀ hsn hrl).mpr hs
    linarith
  by_cases hp : (retained P T).Nonempty
  · obtain ⟨F,hF,G,hG,hFB,hGR,hFG⟩ := dense_region_subset (retained P T) Q hp D hB
      (fun U hU => (hconf U hU).2)
      (fun p hp => hcover p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)
    refine ⟨F,hF.trans (Finset.filter_subset _ _),G,hG,hFB,hGR,?_⟩
    have hcoef : (D.card : ℝ)+((retained P T).card : ℝ)/B ≤
        43*(1+(R*cuttingLog Q.card+1)^2)+(P.card : ℝ)/B :=
      add_le_add hDc (div_le_div_of_nonneg_right hrP (Nat.cast_nonneg _))
    have hm := mul_le_mul_of_nonneg_right hcoef (incidences_nonneg F G)
    have hsplit := incidence_deletion_split P Q T
    linarith
  · refine ⟨∅,Finset.empty_subset _,∅,Finset.empty_subset _,by simp,by simp; positivity,?_⟩
    have he : retained P T=∅ := Finset.not_nonempty_iff_eq_empty.mp hp
    have hz : incidences (retained P T) Q=0 := by simp [he,incidences,degree]
    have hz' : incidences ∅ ∅=0 := by simp [incidences]
    rw [hz',mul_zero,add_zero]
    have hsplit := incidence_deletion_split P Q T
    linarith

end PlanarUnitDistances.CircleIncidence

end OAI
