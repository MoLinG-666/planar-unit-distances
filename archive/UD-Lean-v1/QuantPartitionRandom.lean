/-
Adapted from OpenAI, openai/math, lean/OAI/Geometry/UnitDistances/Sampling.lean,
tree at https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15
Apache License 2.0 (see QuantPartition-LICENSE.txt).
Changes: limited imports and prerequisite declarations, split into modules,
removed unrelated results and ported to Lean 4.37.1.
-/
module
public import QuantPartitionCells

@[expose] public section
namespace OAI

namespace PlanarUnitDistances.FiniteSampling
open Finset Classical

lemma avoiding_count {A : Type*} [Fintype A] (C : Finset A) (s : ℕ) :
    ((univ : Finset (Fin s → A)).filter (fun f => ∀ i, f i ∉ C)).card =
      (Fintype.card A-C.card)^s := by
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun (_ : Fin s) a => a ∉ C))]
  rw [Fintype.card_fun,Fintype.card_subtype_compl]
  simp only [Fintype.card_fin,Fintype.card_coe]

lemma exists_hit {A I : Type*} [Fintype A] (K : Finset I) (C : I → Finset A)
    (s : ℕ) (h : (∑ i ∈ K, (Fintype.card A-(C i).card)^s) < (Fintype.card A)^s) :
    ∃ f : Fin s → A, ∀ i ∈ K, ∃ j, f j ∈ C i := by
  let bad : Finset (Fin s → A) := K.biUnion
    (fun i => univ.filter (fun f => ∀ j, f j ∉ C i))
  have hbad : bad.card < Fintype.card (Fin s → A) := by
    apply Finset.card_biUnion_le.trans_lt
    simpa only [avoiding_count,Fintype.card_fun,Fintype.card_fin] using h
  have hnot : ∃ f : Fin s → A, f ∉ bad := by
    by_contra hn
    push Not at hn
    have he : bad=univ := Finset.eq_univ_of_forall hn
    rw [he,Finset.card_univ] at hbad
    exact lt_irrefl _ hbad
  obtain ⟨f,hf⟩ := hnot
  refine ⟨f,?_⟩
  intro i hi
  by_contra hn
  push Not at hn
  exact hf (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩)

lemma exists_hit_of_exponential {A I : Type*} [Fintype A]
    (hA : 0<Fintype.card A) (K : Finset I) (C : I → Finset A)
    {q : ℝ} (s : ℕ)
    (hC : ∀ i ∈ K, q ≤ ((C i).card : ℝ)/Fintype.card A)
    (hprob : (K.card : ℝ)*Real.exp (-(s : ℝ)*q)<1) :
    ∃ f : Fin s → A, ∀ i ∈ K, ∃ j, f j ∈ C i := by
  have hl : (0 : ℝ)<Fintype.card A := Nat.cast_pos.mpr hA
  apply exists_hit K C s
  have hpow : (0 : ℝ)<(Fintype.card A : ℝ)^s := pow_pos hl s
  have hc (i : I) (hi : i ∈ K) :
      ((Fintype.card A-(C i).card : ℕ) : ℝ)^s ≤
        (Fintype.card A : ℝ)^s*Real.exp (-(s : ℝ)*q) := by
    have hcard : (C i).card ≤ Fintype.card A := Finset.card_le_univ _
    have he : ((Fintype.card A-(C i).card : ℕ) : ℝ)/(Fintype.card A : ℝ) ≤ Real.exp (-q) := by
      rw [Nat.cast_sub hcard,sub_div,div_self hl.ne']
      exact (sub_le_sub_left (hC i hi) 1).trans (Real.one_sub_le_exp_neg q)
    have he' := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hl.le) he s
    rw [div_pow,← Real.exp_natCast_mul] at he'
    have hid : (s : ℝ)*(-q)= -(s : ℝ)*q := by ring
    rw [hid] at he'
    exact (div_le_iff₀ hpow).mp he' |>.trans_eq (mul_comm _ _)
  have hh : (∑ i ∈ K, (((Fintype.card A-(C i).card : ℕ)^s : ℕ) : ℝ)) <
      (Fintype.card A : ℝ)^s := by
    calc
      _ ≤ ∑ _i ∈ K, (Fintype.card A : ℝ)^s*Real.exp (-(s : ℝ)*q) := by
        apply Finset.sum_le_sum
        intro i hi
        simpa only [Nat.cast_pow] using hc i hi
      _ = (Fintype.card A : ℝ)^s*((K.card : ℝ)*Real.exp (-(s : ℝ)*q)) := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        ring
      _ < _ := by simpa using mul_lt_mul_of_pos_left hprob hpow
  exact_mod_cast hh

noncomputable def sampleSize (R : ℝ) (N : ℕ) : ℕ :=
  Nat.ceil (R*Real.log (10*((N : ℝ)+1)))

lemma sampleSize_error {R : ℝ} (hR : 0<R) (N : ℕ) :
    (N : ℝ)*Real.exp (-(sampleSize R N : ℝ)/R)<1/10 := by
  have hN : (0 : ℝ)<10*((N : ℝ)+1) := by positivity
  have hs : R*Real.log (10*((N : ℝ)+1)) ≤ (sampleSize R N : ℝ) := Nat.le_ceil _
  have hd : Real.log (10*((N : ℝ)+1)) ≤ (sampleSize R N : ℝ)/R := by
    apply (le_div_iff₀ hR).mpr
    simpa only [mul_comm] using hs
  have he : Real.exp (-(sampleSize R N : ℝ)/R) ≤ (10*((N : ℝ)+1))⁻¹ := by
    calc
      _ ≤ Real.exp (-Real.log (10*((N : ℝ)+1))) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div]
        exact neg_le_neg hd
      _ = _ := by rw [Real.exp_neg,Real.exp_log hN]
  apply (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg N)).trans_lt
  rw [← div_eq_mul_inv]
  apply (div_lt_iff₀ hN).mpr
  linarith

lemma sampleSize_pos {R : ℝ} (hR : 0<R) (N : ℕ) : 0<sampleSize R N := by
  apply (Nat.lt_ceil (α := ℝ)).mpr
  have hN : (1 : ℝ)<10*((N : ℝ)+1) := by have hh : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
  simpa using mul_pos hR (Real.log_pos hN)

lemma sampleSize_le {R : ℝ} (hR : 0<R) {N M : ℕ} (hNM : N≤M) :
    (sampleSize R N : ℝ) ≤ R*Real.log (10*((M : ℝ)+1))+1 := by
  apply le_of_lt
  have hN : (1 : ℝ) ≤ 10*((N : ℝ)+1) := by have hh : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
  apply (Nat.ceil_lt_add_one (mul_nonneg hR.le (Real.log_nonneg hN))).trans_le
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ hR.le
  exact Real.log_le_log (by positivity) (by exact_mod_cast (Nat.mul_le_mul_left 10 (Nat.add_le_add_right hNM 1)))

lemma exists_hit_large_conflicts {A I : Type*} [Fintype A]
    (hA : 0<Fintype.card A) (K : Finset I) (C : I → Finset A)
    {R : ℝ} (hR : 0<R) :
    ∃ f : Fin (sampleSize R K.card) → A,
      ∀ i ∈ K, (Fintype.card A : ℝ)/R < (C i).card → ∃ j, f j ∈ C i := by
  let B := K.filter (fun i => (Fintype.card A : ℝ)/R < (C i).card)
  have hq (i : I) (hi : i ∈ B) : 1/R ≤ ((C i).card : ℝ)/Fintype.card A := by
    have hl : (0 : ℝ)<Fintype.card A := Nat.cast_pos.mpr hA
    have hh := (Finset.mem_filter.mp hi).2
    apply le_of_lt
    apply (div_lt_div_iff₀ hR hl).mpr
    have hh' := (div_lt_iff₀ hR).mp hh
    simpa only [one_mul] using hh'
  have he : (B.card : ℝ)*Real.exp (-(sampleSize R K.card : ℝ)*(1/R))<1 := by
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _))
      (Real.exp_pos _).le).trans_lt
    have hh := sampleSize_error hR K.card
    rw [mul_one_div] at ⊢
    exact hh.trans (by norm_num)
  obtain ⟨f,hf⟩ := exists_hit_of_exponential hA B C (sampleSize R K.card) hq he
  exact ⟨f,fun i hi hci => hf i (Finset.mem_filter.mpr ⟨hi,hci⟩)⟩

lemma sum_sample_coordinate {A J : Type*} [Fintype A] [Fintype J] [DecidableEq J]
    (hA : 0<Fintype.card A) (w : A → ℝ) (j : J) :
    ∑ f : J → A, w (f j) = (Fintype.card (J → A) : ℝ)*((∑ a, w a)/Fintype.card A) := by
  let e := Equiv.piSplitAt j (fun _ : J => A)
  have he : ∑ f : J → A, w (f j) = ∑ z : A × ({i : J // i≠j} → A), w z.1 :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [he,Fintype.sum_prod_type]
  simp only [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  have hc := Fintype.card_congr e
  rw [Fintype.card_prod] at hc
  have hc' : (Fintype.card (J → A) : ℝ) =
      (Fintype.card A : ℝ)*(Fintype.card ({i : J // i≠j} → A) : ℝ) := by exact_mod_cast hc
  rw [hc']
  have ha : (Fintype.card A : ℝ)≠0 := ne_of_gt (Nat.cast_pos.mpr hA)
  field_simp
  simp [mul_comm]

lemma sum_sample_cost {A : Type*} [Fintype A] (hA : 0<Fintype.card A)
    (w : A → ℝ) (s : ℕ) :
    ∑ f : Fin s → A, ∑ j, w (f j) =
      (Fintype.card A : ℝ)^s*((s : ℝ)*((∑ a, w a)/Fintype.card A)) := by
  calc
    _ = ∑ j : Fin s, ∑ f : Fin s → A, w (f j) := by exact Finset.sum_comm
    _ = ∑ _j : Fin s, (Fintype.card (Fin s → A) : ℝ)*((∑ a, w a)/Fintype.card A) := by
      apply Finset.sum_congr rfl
      intro j _
      exact sum_sample_coordinate hA w j
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Fintype.card_fun,Nat.cast_pow]
      ring

lemma exists_low_cost_in_large_set {B : Type*} [Fintype B]
    (hB : 0<Fintype.card B) (S : Finset B) (w : B → ℝ) (a : ℝ)
    (hw : ∀ b, 0≤w b) (hs : (Fintype.card B : ℝ)/2 < S.card)
    (hmean : ∑ b, w b ≤ (Fintype.card B : ℝ)*a) :
    ∃ b ∈ S, w b≤2*a := by
  have hn : S.Nonempty := Finset.card_pos.mp (by
    have hh : (0 : ℝ)<S.card := (half_pos (Nat.cast_pos.mpr hB)).trans hs
    exact_mod_cast hh)
  have ha : 0≤a := by
    have hh := (Finset.sum_nonneg (fun b _ => hw b)).trans hmean
    exact nonneg_of_mul_nonneg_right hh (Nat.cast_pos.mpr hB)
  by_contra! hbad
  have hlt : (S.card : ℝ)*(2*a) < ∑ b ∈ S, w b := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_lt_sum_of_nonempty hn (fun b hb => hbad b hb))
  have hsum : ∑ b ∈ S, w b ≤ ∑ b, w b :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun b _ _ => hw b)
  have hc : (Fintype.card B : ℝ)*a ≤ (S.card : ℝ)*(2*a) := by nlinarith
  exact (not_lt_of_ge (hmean.trans hc)) (hlt.trans_le hsum)

lemma avoiding_count_le {A : Type*} [Fintype A] (hA : 0<Fintype.card A)
    (C : Finset A) (s : ℕ) {q : ℝ} (hC : q ≤ (C.card : ℝ)/Fintype.card A) :
    ((((univ : Finset (Fin s → A)).filter (fun f => ∀ j, f j ∉ C)).card) : ℝ) ≤
      (Fintype.card A : ℝ)^s*Real.exp (-(s : ℝ)*q) := by
  rw [avoiding_count,Nat.cast_pow]
  have hl : (0 : ℝ)<Fintype.card A := Nat.cast_pos.mpr hA
  have hcard : C.card ≤ Fintype.card A := Finset.card_le_univ _
  have he : ((Fintype.card A-C.card : ℕ) : ℝ)/(Fintype.card A : ℝ) ≤ Real.exp (-q) := by
    rw [Nat.cast_sub hcard,sub_div,div_self hl.ne']
    exact (sub_le_sub_left hC 1).trans (Real.one_sub_le_exp_neg q)
  have he' := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hl.le) he s
  rw [div_pow,← Real.exp_natCast_mul] at he'
  have hid : (s : ℝ)*(-q)= -(s : ℝ)*q := by ring
  rw [hid] at he'
  exact (div_le_iff₀ (pow_pos hl s)).mp he' |>.trans_eq (mul_comm _ _)

lemma exists_hit_large_conflicts_with_cost {A I : Type*} [Fintype A]
    (hA : 0<Fintype.card A) (K : Finset I) (C : I → Finset A)
    (w : A → ℝ) (hw : ∀ a, 0≤w a) {R : ℝ} (hR : 0<R) :
    ∃ f : Fin (sampleSize R K.card) → A,
      (∀ i ∈ K, (Fintype.card A : ℝ)/R < (C i).card → ∃ j, f j ∈ C i) ∧
      ∑ j, w (f j) ≤ 2*(sampleSize R K.card : ℝ)*((∑ a, w a)/Fintype.card A) := by
  let s := sampleSize R K.card
  let B := K.filter (fun i => (Fintype.card A : ℝ)/R < (C i).card)
  let bad : Finset (Fin s → A) := B.biUnion
    (fun i => univ.filter (fun f => ∀ j, f j ∉ C i))
  have hl : (0 : ℝ)<Fintype.card A := Nat.cast_pos.mpr hA
  have hprob : (bad.card : ℝ) < (Fintype.card A : ℝ)^s/10 := by
    have hc (i : I) (hi : i ∈ B) :
        ((((univ : Finset (Fin s → A)).filter (fun f => ∀ j, f j ∉ C i)).card) : ℝ) ≤
          (Fintype.card A : ℝ)^s*Real.exp (-(s : ℝ)/R) := by
      have hq : 1/R ≤ ((C i).card : ℝ)/Fintype.card A := by
        apply le_of_lt
        apply (div_lt_div_iff₀ hR hl).mpr
        simpa only [one_mul] using (div_lt_iff₀ hR).mp (Finset.mem_filter.mp hi).2
      simpa only [mul_one_div] using avoiding_count_le hA (C i) s hq
    calc
      _ ≤ ∑ i ∈ B, ((((univ : Finset (Fin s → A)).filter (fun f => ∀ j, f j ∉ C i)).card) : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := B) (t := fun i => (univ : Finset (Fin s → A)).filter (fun f => ∀ j, f j ∉ C i)))
      _ ≤ ∑ _i ∈ B, (Fintype.card A : ℝ)^s*Real.exp (-(s : ℝ)/R) := Finset.sum_le_sum hc
      _ = (Fintype.card A : ℝ)^s*((B.card : ℝ)*Real.exp (-(s : ℝ)/R)) := by
        simp only [Finset.sum_const,nsmul_eq_mul]; ring
      _ ≤ (Fintype.card A : ℝ)^s*((K.card : ℝ)*Real.exp (-(s : ℝ)/R)) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hl.le s)
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact_mod_cast Finset.card_filter_le K _
      _ < _ := by
        have hh := mul_lt_mul_of_pos_left (sampleSize_error hR K.card) (pow_pos hl s)
        simpa only [mul_one_div] using hh
  have htotal : Fintype.card (Fin s → A)=(Fintype.card A)^s := by simp
  have hS : (Fintype.card (Fin s → A) : ℝ)/2 < ((univ \ bad).card : ℝ) := by
    have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
    have hc' : ((univ \ bad).card : ℝ)+(bad.card : ℝ)=(Fintype.card A : ℝ)^s := by
      have hh : (univ \ bad).card+bad.card=(Fintype.card A)^s := by simpa using hc
      exact_mod_cast hh
    rw [htotal,Nat.cast_pow]
    linarith [pow_pos hl s]
  obtain ⟨f,hf,hcost⟩ := exists_low_cost_in_large_set
    (by rw [htotal]; exact pow_pos hA s) (univ \ bad) (fun f => ∑ j, w (f j))
    ((s : ℝ)*((∑ a, w a)/Fintype.card A))
    (fun f => Finset.sum_nonneg (fun j _ => hw (f j))) hS
    (by rw [sum_sample_cost hA w,htotal,Nat.cast_pow])
  refine ⟨f,?_,by simpa only [mul_assoc] using hcost⟩
  intro i hi hci
  by_contra! hn
  exact (Finset.mem_sdiff.mp hf).2 (Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_filter.mpr ⟨hi,hci⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩)

end PlanarUnitDistances.FiniteSampling

namespace PlanarUnitDistances.CircleCutting
open Finset Classical

noncomputable def conflicts (Q : Finset Plane) (U : Set Plane) : Finset Plane :=
  Q.filter (fun c => ∃ p ∈ U, dist p c=1)

lemma conflicts_subtype_card (Q : Finset Plane) (U : Set Plane) :
    ((univ : Finset Q).filter (fun (c : Q) => ∃ p ∈ U, dist p (c : Plane)=1)).card=(conflicts Q U).card := by
  apply Finset.card_bij (fun (c : Q) _ => (c : Plane))
  · intro c hc
    exact Finset.mem_filter.mpr ⟨c.property,(Finset.mem_filter.mp hc).2⟩
  · intro c _ d _ h
    exact Subtype.ext h
  · intro c hc
    exact ⟨⟨c,(Finset.mem_filter.mp hc).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hc).2⟩,rfl⟩

theorem cutting_good_position (P Q : Finset Plane) (hQ : Q.Nonempty)
    (hpos : ∀ T ⊆ Q, ∀ p ∈ P, (∀ c ∈ T, dist p c≠1) → p 0 ∉ eventAbscissas T)
    (w : Plane → ℝ) (hw : ∀ c ∈ Q, 0≤w c) {R : ℝ} (hR : 0<R) :
    ∃ (f : Fin (FiniteSampling.sampleSize R (candidateCodes Q).card) → Plane)
      (D : Finset (Set Plane)),
      (∀ j, f j ∈ Q) ∧
      (∑ j, w (f j) ≤ 2*(FiniteSampling.sampleSize R (candidateCodes Q).card : ℝ)*
        ((∑ c ∈ Q, w c)/Q.card)) ∧
      D.card ≤ 43*(1+(FiniteSampling.sampleSize R (candidateCodes Q).card)^2) ∧
      (∀ U ∈ D, IsOpen U ∧ ((conflicts Q U).card : ℝ)≤(Q.card : ℝ)/R) ∧
      (∀ p ∈ P, (∀ j, dist p (f j)≠1) → ∃ U ∈ D, p ∈ U) := by
  let C (r : RegionCode) : Finset Q := univ.filter (fun (c : Q) => ∃ p ∈ codeRegion r, dist p (c : Plane)=1)
  have hl : 0<Fintype.card Q := by simpa using hQ.card_pos
  obtain ⟨f,hf,hcost⟩ := FiniteSampling.exists_hit_large_conflicts_with_cost hl (candidateCodes Q)
    C (fun c => w c) (fun c => hw c c.property) hR
  let T := univ.image (fun j => (f j : Plane))
  have hT : T ⊆ Q := by
    intro c hc
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
    exact (f j).property
  obtain ⟨d⟩ := arrangement_exists T
  let D := d.pieces.image (fun r => region d.a r.1 r.2.1 r.2.2)
  refine ⟨fun j => f j,D,fun j => (f j).property,?_,?_,?_,?_⟩
  · have hs : ∑ c ∈ Q, w c=∑ c : Q, w c := Finset.sum_subtype Q (fun _ => Iff.rfl) w
    simpa only [hs,Fintype.card_coe] using hcost
  · apply Finset.card_image_le.trans (d.pieces_card.trans ?_)
    have ht : T.card ≤ FiniteSampling.sampleSize R (candidateCodes Q).card := by
      exact Finset.card_image_le.trans_eq (by simp)
    gcongr
  · intro U hU
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hU
    refine ⟨region_open _ _ _ _,?_⟩
    obtain ⟨c,hc,he⟩ := d.piece_description hT hr
    by_contra! hbad
    have hbig : (Fintype.card Q : ℝ)/R < ((C c).card : ℝ) := by
      simpa only [C,conflicts_subtype_card,Fintype.card_coe,← he] using hbad
    obtain ⟨j,hj⟩ := hf c hc hbig
    obtain ⟨p,hp,hpf⟩ := (Finset.mem_filter.mp hj).2
    rw [← he] at hp
    exact d.piece_avoids hr p hp (f j) (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩) hpf
  · intro p hp havoid
    have hpT : ∀ c ∈ T, dist p c≠1 := by
      intro c hc
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
      exact havoid j
    obtain ⟨r,hr,hpr⟩ := d.pieces_cover (hpos T hT p hp hpT) hpT
    exact ⟨_,Finset.mem_image.mpr ⟨r,hr,rfl⟩,hpr⟩

lemma rotate_continuous (e : Plane) : Continuous (rotate e) := by
  unfold rotate projection
  fun_prop

lemma conflicts_rotate (Q : Finset Plane) (e : Plane) (he : (e 0)^2+(e 1)^2=1)
    (U : Set Plane) :
    conflicts (Q.image (rotate e)) U=(conflicts Q ((rotate e) ⁻¹' U)).image (rotate e) := by
  ext c
  simp only [conflicts,Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨⟨c,hc,rfl⟩,p,hp,hpc⟩
    obtain ⟨p,rfl⟩ := rotate_surjective e he p
    exact ⟨c,⟨hc,p,hp,by simpa only [rotate_dist e he] using hpc⟩,rfl⟩
  · rintro ⟨c,⟨hc,p,hp,hpc⟩,rfl⟩
    exact ⟨⟨c,hc,rfl⟩,rotate e p,hp,by simpa only [rotate_dist e he] using hpc⟩

noncomputable def cuttingLog (l : ℕ) : ℝ := Real.log (10*(81*(1+(l : ℝ))^6+1))

theorem cutting_with_cost (P Q : Finset Plane) (hQ : Q.Nonempty)
    (w : Plane → ℝ) (hw : ∀ c ∈ Q, 0≤w c) {R : ℝ} (hR : 0<R) :
    ∃ (s : ℕ) (T : Finset Plane) (D : Finset (Set Plane)),
      (s : ℝ) ≤ R*cuttingLog Q.card+1 ∧ T ⊆ Q ∧ T.card ≤ s ∧
      (∑ c ∈ T, w c ≤ 2*(s : ℝ)*((∑ c ∈ Q, w c)/Q.card)) ∧
      D.card ≤ 43*(1+s^2) ∧
      (∀ U ∈ D, IsOpen U ∧ ((conflicts Q U).card : ℝ)≤(Q.card : ℝ)/R) ∧
      (∀ p ∈ P, (∀ c ∈ T, dist p c≠1) → ∃ U ∈ D, p ∈ U) := by
  obtain ⟨e,he,hpos⟩ := good_rotated_position P Q
  let v : Plane ≃ Plane := Equiv.ofBijective (rotate e) ⟨rotate_injective e he,rotate_surjective e he⟩
  have hv (p : Plane) : v p=rotate e p := rfl
  let Q' := Q.image (rotate e)
  obtain ⟨f,D,hf,hcost,hD,hconf,hcover⟩ := cutting_good_position
    (P.image (rotate e)) Q' (Finset.Nonempty.image hQ _) hpos (fun c => w (v.symm c))
    (by intro c hc; change c ∈ Q.image (rotate e) at hc
        obtain ⟨c₀,hc₀,heq⟩ := Finset.mem_image.mp hc
        rw [← heq,← hv,Equiv.symm_apply_apply]
        exact hw c₀ hc₀) hR
  let s := FiniteSampling.sampleSize R (candidateCodes Q').card
  let g : Fin s → Plane := fun j => v.symm (f j)
  let T := univ.image g
  let D' := D.image (fun U => (rotate e) ⁻¹' U)
  have hcQ : Q'.card=Q.card := Finset.card_image_of_injective Q (rotate_injective e he)
  have hsum : ∑ c ∈ Q', (fun c => w (v.symm c)) c=∑ c ∈ Q, w c := by
    rw [Finset.sum_image (rotate_injective e he).injOn]
    simp only [← hv,Equiv.symm_apply_apply]
  have hg (j : Fin s) : g j ∈ Q := by
    obtain ⟨c,hc,hcf⟩ := Finset.mem_image.mp (hf j)
    have hh : g j=c := by change v.symm (f j)=c; rw [← hcf,← hv,v.symm_apply_apply]
    rwa [hh]
  refine ⟨s,T,D',?_,?_,?_,?_,?_,?_,?_⟩
  · have hh := FiniteSampling.sampleSize_le hR (candidateCodes_card Q')
    simpa only [hcQ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,cuttingLog,Nat.cast_ofNat] using hh
  · intro c hc
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
    exact hg j
  · exact Finset.card_image_le.trans_eq (by simp)
  · have hh : ∑ c ∈ T, w c ≤ ∑ j, w (g j) :=
      Finset.sum_image_le_of_nonneg (fun c hc => by
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
        exact hw _ (hg j))
    exact hh.trans (by simpa only [hsum,hcQ,Function.comp_apply] using hcost)
  · exact Finset.card_image_le.trans hD
  · intro U hU
    obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
    refine ⟨(hconf V hV).1.preimage (rotate_continuous e),?_⟩
    have hh := (hconf V hV).2
    rw [conflicts_rotate Q e he,Finset.card_image_of_injective _ (rotate_injective e he),hcQ] at hh
    exact hh
  · intro p hp havoid
    have ha : ∀ j, dist (rotate e p) (f j)≠1 := by
      intro j hj
      have hh : f j=rotate e (g j) := (v.apply_symm_apply (f j)).symm
      rw [hh,rotate_dist e he] at hj
      exact havoid (g j) (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩) hj
    obtain ⟨U,hU,hpU⟩ := hcover (rotate e p) (Finset.mem_image.mpr ⟨p,hp,rfl⟩) ha
    exact ⟨_,Finset.mem_image.mpr ⟨U,hU,rfl⟩,hpU⟩

end PlanarUnitDistances.CircleCutting

end OAI
