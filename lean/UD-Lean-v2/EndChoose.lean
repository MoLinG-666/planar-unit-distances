module
public import EndCurve

@[expose] public section
noncomputable section
namespace RichCircles.Split
open Finset Cuts Walk Cuts.Arithmetic Filter
open scoped Classical

variable {P : Type} [Fintype P] [Nonempty P]
abbrev V := MvPolynomial.restrictTotalDegree (Fin 2) ℂ 256
def depth := Module.finrank ℂ V
def kill (z : P → XY) (A : Finset P) : Submodule ℂ V where
  carrier := {f | ∀ i ∈ A, atPoint (z i) f.val = 0}
  add_mem' := by
    intro f g a b i hi
    change atPoint (z i) (f.val+g.val) = 0
    rw [map_add,a i hi,b i hi,zero_add]
  zero_mem' := fun i _ => map_zero _
  smul_mem' := by
    intro c f a i hi
    change atPoint (z i) (c • f.val) = 0
    rw [MvPolynomial.smul_eq_C_mul,map_mul,a i hi,mul_zero]

variable (z : P → XY) (R : P → P → Prop) (d : ℝ)
omit [Fintype P] [Nonempty P] in
lemma reduce (A : Finset P) (f : V) (ha : f ∈ kill z A) (x : P)
    (hx : atPoint (z x) f.val ≠ 0) :
    Module.finrank ℂ (kill z (insert x A)) < Module.finrank ℂ (kill z A) := by
  apply Submodule.finrank_lt_finrank_of_lt
  constructor
  · exact fun _ h i hi => h i (mem_insert_of_mem hi)
  · exact fun h => hx (h ha x (mem_insert_self _ _))

def enough (r : P) := ∀ f : Poly, f.totalDegree ≤ 256 → f ≠ 0 →
  d ≤ ((univ.filter fun x => R x r ∧ atPoint (z x) f ≠ 0).card:ℝ)

lemma bcard {T : Type} [Fintype T] (p : T → Prop) [DecidablePred p] :
    ∑ i, bit (p i) = ((univ.filter p).card : ℝ) := by
  exact (sum_congr rfl (fun i _ => show bit (p i) = if p i then (1:ℝ) else 0 by by_cases h : p i <;> simp [bit,h])).trans (sum_boole p univ)

lemma extend (t : Finset P) (e : ∀ r ∈ t, enough z R d r)
    (f : Poly) (hf : f.totalDegree ≤ 256) (hn : f ≠ 0) (hd : 0 < d) (ht : 0 < (t.card:ℝ)) :
    ∃ x, atPoint (z x) f ≠ 0 ∧ (t.card:ℝ)*d ≤ (Fintype.card P:ℝ) * (t.filter (R x)).card := by
  let g := fun x r => bit (R x r ∧ atPoint (z x) f ≠ 0)
  let a := fun x => ∑ r ∈ t, g x r
  obtain ⟨x,_,h⟩ := exists_max_image univ a univ_nonempty
  have lo : (t.card:ℝ)*d ≤ (Fintype.card P:ℝ) * a x := by
    calc
      _ = ∑ _r ∈ t, d := by simp
      _ ≤ ∑ r ∈ t, ∑ y, g y r := by
        apply sum_le_sum
        intro r hr
        exact (e r hr f hf hn).trans_eq (bcard _).symm
      _ = ∑ y, a y := sum_comm
      _ ≤ ∑ _y : P, a x := sum_le_sum h
      _ = _ := by simp
  refine ⟨x,?_,?_⟩
  · intro hx
    have eq : a x = 0 := by simp [a,g,hx,bit]
    rw [eq,mul_zero] at lo
    exact (mul_pos ht hd).not_ge lo
  · apply lo.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have eq : ((t.filter (R x)).card:ℝ) = ∑ r ∈ t, bit (R x r) := by simp [bit]
    rw [eq]
    exact sum_le_sum fun _ _ => bitMono And.left

lemma select (hd : 0 < d) {L : ℝ} (hl : 1 ≤ L) (bound : (Fintype.card P:ℝ) ≤ d*L)
    (t : Finset P) (e : ∀ r ∈ t, enough z R d r) (large : 6*L^depth ≤ (t.card:ℝ)) :
    ∃ A : Finset P, ∃ b : J → P, Function.Injective b ∧
      Detects (fun i : A => z i) 256 ∧ ∀ i ∈ A, ∀ j, R i (b j) := by
  suffices aux : ∀ n : ℕ, ∀ A t : Finset P, Module.finrank ℂ (kill z A) ≤ n →
      (∀ r ∈ t, enough z R d r) → 6*L^n ≤ (t.card:ℝ) → (∀ i ∈ A, ∀ r ∈ t, R i r) →
      ∃ A : Finset P, ∃ b : J → P, Function.Injective b ∧
        Detects (fun i : A => z i) 256 ∧ ∀ i ∈ A, ∀ j, R i (b j) from
    aux depth ∅ t (Submodule.finrank_le _) e large (by simp)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A T hn he ht ha
    have ll : 0 < L := by linarith
    by_cases k : Detects (fun i : A => z i) 256
    · have size : Fintype.card J ≤ Fintype.card T := by
        rw [Fintype.card_coe,Fintype.card_fin]
        have h : (6:ℝ) ≤ T.card := (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hl)).trans ht
        exact_mod_cast h
      obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le size
      exact ⟨A,fun j => (b j).val,Subtype.val_injective.comp b.injective,k,fun i hi j => ha i hi _ (b j).property⟩
    unfold Detects at k
    push Not at k
    obtain ⟨f,hf,v,h⟩ := k
    obtain ⟨x,hx,b⟩ := extend z R d T he f hf h hd (lt_of_lt_of_le (by positivity) ht)
    let f' : V := ⟨f,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hf⟩
    have u := lt_of_lt_of_le (reduce z A f' (fun i hi => v ⟨i,hi⟩) x hx) hn
    refine ih (n-1) (by omega) (insert x A) (T.filter (R x)) (by omega)
      (fun r hr => he r (mem_filter.mp hr).1) ?_ ?_
    · apply le_of_mul_le_mul_right _ (mul_pos ll hd)
      calc
        _ = 6*L^n*d := by
          have k : L^n = L^(n-1)*L := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
          rw [k];ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right ht hd.le).trans
          (b.trans ((mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg _)).trans_eq (by ring)))
    · intro i hi r hr
      rcases mem_insert.mp hi with rfl|hy
      · exact (mem_filter.mp hr).2
      · exact ha _ hy _ (mem_filter.mp hr).1

end RichCircles.Split
end
