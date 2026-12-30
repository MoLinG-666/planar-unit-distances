module
public import ActualAccuracy
public import RichCircles.Statement

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk Finset Filter GridPatterns
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {π : Partition Q} {p : Params}


namespace Pick
namespace Input
variable (X : Input)
def sameDegree := ∀ q, (((univ.filter (fun x => X.E x q)).card:ℝ)) = X.k
theorem countRight (h : X.sameDegree) : X.m ≤ 2*X.N^2 := by
  let B := fun (x y : X.P) (q : X.Q) => bit (x ≠ y ∧ X.E x q ∧ X.E y q)
  have row (q : X.Q) : (1:ℝ) ≤ ∑ x, ∑ y, B x y q := by
    have hk : 2 ≤ ((univ.filter fun x => X.E x q).card : ℝ) := (h q).symm ▸ X.rich
    have ht : 2 ≤ (univ.filter fun x => X.E x q).card := by exact_mod_cast hk
    obtain ⟨x,hx,y,hy,hn⟩ := one_lt_card.mp ht
    have e : B x y q = 1 := bit_of ⟨hn,(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩
    rw [← e]
    exact (single_le_sum (f := fun y => B x y q) (fun _ _ => bit_nn _) (mem_univ _)).trans
      (single_le_sum (f := fun x => ∑ y, B x y q)
        (fun _ _ => sum_nonneg fun _ _ => bit_nn _) (mem_univ _))
  have col (x y : X.P) : ∑ q, B x y q ≤ 2 := by
    by_cases k : x = y
    · simp [B,k,bit]
    · have t := common X.iz X.iu X.edge x y k
      simp only [B,k,ne_eq,not_false_eq_true,true_and,bit,sum_boole]
      exact_mod_cast t
  calc
    X.m = ∑ _q : X.Q, (1:ℝ) := by simp [m,size]
    _ ≤ ∑ q, ∑ x, ∑ y, B x y q := sum_le_sum fun q _ => row q
    _ = ∑ x, ∑ y, ∑ q, B x y q := by
      rw [sum_comm];apply sum_congr rfl;intro x _;rw [sum_comm]
    _ ≤ ∑ _x : X.P, ∑ _y : X.P, (2:ℝ) := sum_le_sum fun x _ => sum_le_sum fun y _ => col x y
    _ = 2*X.N^2 := by simp only [N,size,sum_const,card_univ,nsmul_eq_mul];ring
end Input

def step (n : ℕ) : ℝ := (n:ℝ)+1
lemma step0 (n : ℕ) : 0 < step n := by unfold step; positivity
lemma step1 (n : ℕ) : 1 ≤ step n := by unfold step; simp

structure Violation (X : Input) (b : ℝ) (n : ℕ) : Prop where
  same : X.sameDegree
  narrow : X.k^(step n) ≤ X.N
  beats : step n * X.N^2 < X.m * X.k^b

lemma original {s t : Finset ℂ} {k n : ℕ} {b : ℝ} (hk : 2 ≤ k)
    (hr : (k:ℝ) ≤ (s.card:ℝ)^(1/step n))
    (rich : ∀ q ∈ t, Rich s k q)
    (bad : step n*(s.card:ℝ)^2 < (t.card:ℝ)*(k:ℝ)^b) :
    ∃ X : Input, Violation X b n := by
  have a : 0 < (t.card:ℝ)*(k:ℝ)^b := lt_of_le_of_lt (mul_nonneg (step0 _).le (sq_nonneg _)) bad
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
  obtain ⟨E,edge,deg,total⟩ := retain (fun x : s => (x:ℂ)) (fun q : t => (q:ℂ)) k h
  let X : Input := ⟨s,t,Subtype.val,Subtype.val,Subtype.val_injective,Subtype.val_injective,
    E,edge,k,by exact_mod_cast hk,total⟩
  have nx : X.N = (s.card:ℝ) := by change (Fintype.card s : ℝ) = _;rw [Fintype.card_coe]
  have mx : X.m = (t.card:ℝ) := by change (Fintype.card t : ℝ) = _;rw [Fintype.card_coe]
  refine ⟨X,fun q => congrArg Nat.cast (deg q),?_,?_⟩
  · rw [nx]
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hr (step0 n).le
    rw [←Real.rpow_mul (Nat.cast_nonneg _),div_mul_cancel₀ _ (step0 n).ne',Real.rpow_one] at h1
    exact h1
  · rw [nx,mx];exact bad
end Pick

end RichCircles.Cuts.Arithmetic
end
