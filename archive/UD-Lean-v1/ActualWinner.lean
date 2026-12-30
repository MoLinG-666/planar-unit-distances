module
public import ActualMax

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk Finset Filter GridPatterns
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q]
variable {G : Graph P Q} {π : Partition Q} {p : Params}


namespace Pick
def portion {T : Type} (s : Finset T) (U : s → Prop) := (univ.filter U).image Subtype.val
lemma portionNum {T : Type} (s : Finset T) (U : s → Prop) :
    ((portion s U).card : ℝ) = num U := by
  rw [portion,card_image_of_injective _ Subtype.val_injective]
  simp [num,bit]
lemma portionSum {T : Type} (s : Finset T) (U : s → Prop) (f : T → ℝ) :
    ∑ i ∈ portion s U, f i = ∑ i : s, f i * bit (U i) := by
  rw [portion,sum_image (Subtype.val_injective.injOn),sum_filter]
  simp [bit]
def subE (E : P → Q → Prop) (s : Finset P) (t : Finset Q) (x : s) (q : t) := E x q
def e (E : P → Q → Prop) (s : Finset P) (t : Finset Q) :=
  ∑ x ∈ s, ∑ q ∈ t, bit (E x q)
omit [Fintype P] [Fintype Q] in
lemma subVol (E : P → Q → Prop) (s : Finset P) (t : Finset Q) (U : s → Prop) (V : t → Prop) :
    e E (portion s U) (portion t V) = vol (subE E s t) U V := by
  rw [e,portionSum]
  simp only [portionSum,vol,subE,Edge.bitAnd,sum_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring
omit [Fintype P] [Fintype Q] in
lemma subTotal (E : P → Q → Prop) (s : Finset P) (t : Finset Q) :
    total (subE E s t) = e E s t := by
  rw [totalEq,e,sum_subtype s (fun i => Iff.rfl)]
  apply sum_congr rfl
  intro i _
  rw [sum_subtype t (fun j => Iff.rfl)]
  rfl
lemma subUpper (E : P → Q → Prop) (s : Finset P) (t : Finset Q) :
    total (subE E s t) ≤ total E := by
  rw [subTotal,totalEq,e]
  exact (sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (subset_univ t)
    (fun _ _ _ => bit_nn _)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => sum_nonneg fun _ _ => bit_nn _))

abbrev size (T : Type) [Fintype T] := (Fintype.card T : ℝ)
lemma size0 (T : Type) [Fintype T] [Nonempty T] : 0 < size T :=
  Nat.cast_pos.mpr Fintype.card_pos
def density (s : Finset P) (t : Finset Q) := (s.card:ℝ)/size P + (t.card:ℝ)/size Q
def score (E : P → Q → Prop) (γ : ℝ) (s : Finset P) (t : Finset Q) :=
  (e E s t - (t.card:ℝ))/(density s t)^(1+γ)

structure Winner (E : P → Q → Prop) (γ : ℝ) (s : Finset P) (t : Finset Q) : Prop where
  pos : 0 < score E γ s t
  best : ∀ u v, score E γ u v ≤ score E γ s t
variable {s : Finset P} {t : Finset Q} {γ : ℝ} {E : P → Q → Prop} [Nonempty P] [Nonempty Q]

lemma whole (E : P → Q → Prop) (γ : ℝ) :
    score E γ univ univ = excess E / (2:ℝ)^(1+γ) := by
  rw [score,density,card_univ,card_univ,div_self (size0 P).ne',div_self (size0 Q).ne',
      show (1:ℝ)+1=2 by norm_num,excess,totalEq];rfl
lemma winner (h : 0 < excess E) (γ : ℝ) : ∃ s t, Winner E γ s t := by
  obtain ⟨⟨s,t⟩,_,a⟩ := exists_max_image univ (fun i : Finset P × Finset Q => score E γ i.1 i.2) univ_nonempty
  refine ⟨s,t,lt_of_lt_of_le ?_ (a (univ,univ) (mem_univ _)),fun u v => a (u,v) (mem_univ _)⟩
  change 0 < score E γ univ univ
  rw [whole];positivity

namespace Winner
variable (w : Winner E γ s t)
include w
lemma plus : 0 < excess (subE E s t) := by
  have k : 0 ≤ density s t := by unfold density size; positivity
  have a := w.pos
  rw [score] at a
  rw [excess,subTotal,Fintype.card_coe]
  exact lt_of_not_ge (fun l => (not_le_of_gt a) (div_nonpos_of_nonpos_of_nonneg l (Real.rpow_nonneg k _)))
lemma active : s.Nonempty ∧ t.Nonempty := by
  have a := w.plus
  rw [excess,subTotal,Fintype.card_coe] at a
  constructor <;> by_contra hn <;> rw [not_nonempty_iff_eq_empty.mp hn] at a <;> simp [e] at a
  exact (not_lt_of_ge (Nat.cast_nonneg _)) a
lemma den : 0 < density s t := by
  exact add_pos (div_pos (Nat.cast_pos.mpr (card_pos.mpr w.active.1)) (size0 P))
    (div_pos (Nat.cast_pos.mpr (card_pos.mpr w.active.2)) (size0 Q))
lemma dominates (u : Finset P) (v : Finset Q) :
    e E u v - v.card ≤ excess (subE E s t) * (density u v / density s t)^(1+γ) := by
  have a := w.best u v
  have k := w.den
  have z : 0 ≤ density u v := by unfold density size; positivity
  by_cases hz : density u v = 0
  · have h : (u.card:ℝ)/size P = 0 := (add_eq_zero_iff_of_nonneg
      (by positivity : 0 ≤ (u.card:ℝ)/size P) (by positivity : 0 ≤ (v.card:ℝ)/size Q)).mp hz |>.1
    have hu : u = ∅ := card_eq_zero.mp (by exact_mod_cast ((div_eq_zero_iff.mp h).resolve_right (size0 P).ne'))
    rw [hu,e,sum_empty]
    exact (sub_nonpos.mpr (Nat.cast_nonneg _)).trans (mul_nonneg w.plus.le
      (Real.rpow_nonneg (by unfold density size; positivity) _))
  · rw [Real.div_rpow z k.le,excess,subTotal,Fintype.card_coe,←mul_div_assoc,mul_comm _ ((density u v)^(1+γ))]
    rw [score,score] at a
    exact (le_div_iff₀ (by positivity)).mpr ((div_le_div_iff₀
      (Real.rpow_pos_of_pos (lt_of_le_of_ne z (Ne.symm hz)) _) (by positivity)).mp a |>.trans_eq (mul_comm _ _))
lemma maximal (hg : 0 < γ) :
    Maximal (subE E s t) (1/(size P*density s t)) (1/(size Q*density s t)) γ := by
  have d := w.den
  have a := size0 P
  have b := size0 Q
  have norm (x y : ℝ) :
      1/(size P*density s t)*x + 1/(size Q*density s t)*y = (x/size P+y/size Q)/density s t := by field_simp
  refine ⟨by positivity,by positivity,hg,w.plus,?_,?_⟩
  · rw [Fintype.card_coe,Fintype.card_coe,norm]; exact div_self d.ne'
  · intro U V
    have h := w.dominates (portion s U) (portion t V)
    rw [subVol,density,portionNum,portionNum] at h
    rw [norm];exact h
end Winner
end Pick

end RichCircles.Cuts.Arithmetic
end
