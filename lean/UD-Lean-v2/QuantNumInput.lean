module
public import QuantNumGraph
public import QuantExplicit

@[expose] public section
noncomputable section
namespace RichCircles.Quant
set_option maxHeartbeats 800000

open Finset Cuts Walk Cuts.Arithmetic
open scoped Classical

/-! ## From finite sets of unit circles to the maximizing graph.

The reduction retains exactly k incidences at each centre before
maximizing, and keeps the full range 1/(6 t_*^3).
-/

lemma coeff_ge : 1 ≤ coeffStar := by
  have h : 1 ≤ tStar := by norm_num [tStar]
  have e : 1 ≤ tStar^310 := one_le_pow₀ h
  unfold coeffStar
  linarith only [e]

lemma pair_rich (P Q : Finset ℂ) {k : ℕ} (hk : 2 ≤ k)
    (rich : ∀ q ∈ Q, Rich P k q) :
    (Q.card:ℝ) * (k:ℝ)^2 ≤ 4 * (P.card:ℝ)^2 := by
  have low (q : ℂ) (hq : q ∈ Q) : (k:ℝ) ≤ heavy P k q := by
    rw [heavy,ite_eq_left (rich q hq)]
    unfold count
    exact_mod_cast rich q hq
  apply le_trans _ (pair_heavy P Q hk)
  have hh := mul_le_mul_of_nonneg_left (sum_le_sum low) (Nat.cast_nonneg (α:=ℝ) k)
  rw [sum_const,nsmul_eq_mul] at hh
  linarith only [hh]

lemma small_rich (P Q : Finset ℂ) {k : ℕ} (hk : 2 ≤ k)
    (rich : ∀ q ∈ Q, Rich P k q) (small : (k:ℝ) ≤ tStar^300) :
    (Q.card:ℝ) * (k:ℝ)^expo ≤ coeffStar * (P.card:ℝ)^2 := by
  have ht : 1 ≤ tStar := by norm_num [tStar]
  have h : 0 < tStar := by linarith
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have e : (k:ℝ)^(expo-2) ≤ tStar^310 := by
    apply le_trans (Real.rpow_le_rpow hk'.le small (by norm_num [expo] : 0 ≤ expo-2))
    rw [← Real.rpow_natCast_mul h.le,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num [expo])
  calc
    _ = (Q.card:ℝ)*(k:ℝ)^2 * (k:ℝ)^(expo-2) := by
      rw [mul_assoc,← Real.rpow_two,← Real.rpow_add hk',add_sub_cancel]
    _ ≤ 4*(P.card:ℝ)^2 * tStar^310 :=
      mul_le_mul (pair_rich P Q hk rich) e (by positivity) (by positivity)
    _ = _ := by unfold coeffStar; ring

/-- Data supplied by an actual violation in the large-k range. -/
structure Candidate (X : Pick.Input) (j : Pick.Choice X selector) : Prop where
  rich : tStar^300 ≤ X.k
  range : X.k^(6*tStar^3) ≤ X.N
  many : X.many 3.02
  degrees : MaxGraph.Bounds j
  uniform : ∀ q, ((univ.filter fun x => X.E x q).card:ℝ) = X.k

theorem get_candidate (s t : Finset ℂ) (k : ℕ) (hk : 2 ≤ k)
    (hr : (k:ℝ) ≤ (s.card:ℝ)^rangeStar)
    (rich : ∀ q ∈ t, Rich s k q)
    (bad : coeffStar*(s.card:ℝ)^2 < (t.card:ℝ)*(k:ℝ)^expo) :
    ∃ (X : Pick.Input) (j : Pick.Choice X selector), Candidate X j := by
  have large : tStar^300 ≤ (k:ℝ) :=
    le_of_not_gt fun h => bad.not_ge (small_rich s t hk rich h.le)
  have a : 0 < (t.card:ℝ)*(k:ℝ)^expo :=
    lt_of_le_of_lt (mul_nonneg (zero_le_one.trans coeff_ge) (sq_nonneg _)) bad
  have ht : t.Nonempty := by
    by_contra h
    simp [not_nonempty_iff_eq_empty.mp h] at a
  obtain ⟨q,hq⟩ := ht
  have hs : s.Nonempty := card_pos.mp (lt_of_lt_of_le (by omega : 0 < k)
    ((rich q hq).trans (card_filter_le _ _)))
  let : Nonempty s := hs.to_subtype
  let : Nonempty t := ⟨⟨q,hq⟩⟩
  have h (q : t) : k ≤ (univ.filter (fun x : s => ‖(x:ℂ) - (q:ℂ)‖ = 1)).card := by
    have u := rich q q.property
    unfold Rich at u
    simp only [dist_eq_norm] at u
    change k ≤ (s.attach.filter (fun x : s => ‖(x:ℂ) - (q:ℂ)‖ = 1)).card
    rw [filter_attach (fun x : ℂ => ‖x - (q:ℂ)‖ = 1),card_map,card_attach]
    exact u
  obtain ⟨E,edge,deg,total⟩ := Pick.retain (fun x : s => (x:ℂ)) (fun q : t => (q:ℂ)) k h
  let X : Pick.Input := ⟨s,t,Subtype.val,Subtype.val,Subtype.val_injective,Subtype.val_injective,
    E,edge,k,by exact_mod_cast hk,total⟩
  have nx : X.N = (s.card:ℝ) := by change (Fintype.card s : ℝ) = _;rw [Fintype.card_coe]
  have mx : X.m = (t.card:ℝ) := by change (Fintype.card t : ℝ) = _;rw [Fintype.card_coe]
  have many : X.many 3.02 := by
    rw [Pick.Input.many,nx,mx,show (3.02:ℝ) = expo by norm_num [expo]]
    exact (le_mul_of_one_le_left (sq_nonneg _) coeff_ge).trans bad.le
  obtain ⟨j⟩ := Pick.choose X selector
  refine ⟨X,j,large,?_,many,MaxGraph.bounds j many large,fun q => congrArg Nat.cast (deg q)⟩
  rw [nx]
  have hp : 0 < 6*tStar^3 := by unfold tStar; positivity
  have hh := Real.rpow_le_rpow (Nat.cast_nonneg _) hr hp.le
  rw [rangeStar,←Real.rpow_mul (Nat.cast_nonneg _),div_mul_cancel₀ _ hp.ne',Real.rpow_one] at hh
  exact hh

theorem finite_of_no_candidate
    (excluded : ∀ X j, ¬ Candidate X j) : FiniteBound expo rangeStar coeffStar := by
  intro s t k hk hr rich
  by_contra! bad
  obtain ⟨X,j,c⟩ := get_candidate s t k hk hr rich bad
  exact excluded X j c

end RichCircles.Quant
end
