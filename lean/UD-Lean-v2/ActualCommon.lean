module
public import ActualMax

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk Finset Filter GridPatterns
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q]
variable {G : Graph P Q} {π : Partition Q} {p : Params}


open scoped ComplexConjugate
namespace Pick
lemma chord {x y u v : ℂ} (ne : x ≠ y)
    (a : ‖x-u‖=1) (b : ‖y-u‖=1) (c : ‖x-v‖=1) (d : ‖y-v‖=1) :
    u = v ∨ u+v = x+y := by
  have eq (p q : ℂ) (h : ‖p-q‖=1) : (p-q)*(conj p-conj q) = 1 := by
    rw [← map_sub,Complex.mul_conj,Complex.normSq_eq_norm_sq,h];norm_num
  have diff (i : ℂ) (h : ‖x-i‖=1) (k : ‖y-i‖=1) :
      (x-i)*(y-i)*(conj x-conj y) = y-x := by
    linear_combination (y-i)*eq x i h - (x-i)*eq y i k
  have hc := mul_right_cancel₀ (sub_ne_zero.mpr ((starRingEnd ℂ).injective.ne ne))
    ((diff u a b).trans (diff v c d).symm)
  have t : (u-v)*(u+v-(x+y)) = 0 := by linear_combination hc
  exact (mul_eq_zero.mp t).imp sub_eq_zero.mp sub_eq_zero.mp

lemma two {T : Type} (s : Finset T) (f : T → ℂ) (i : Function.Injective f)
    (w : ℂ) (e : ∀ u ∈ s, ∀ v ∈ s, u=v ∨ f u + f v = w) : s.card ≤ 2 := by
  by_cases hs : s.Nonempty
  · obtain ⟨u,hu⟩ := hs
    by_cases ht : ∃ v ∈ s, u ≠ v
    · obtain ⟨v,hv,hn⟩ := ht
      apply le_trans (card_le_card (show s ⊆ {u,v} from ?_)) card_le_two
      intro r hr
      rcases e u hu r hr with h|h
      · simp [h]
      · have hr' := i (add_left_cancel (h.trans ((e u hu v hv).resolve_left hn).symm))
        simp [hr']
    · apply le_trans (card_le_card (show s ⊆ {u,u} from ?_)) card_le_two
      intro r hr
      have k : u = r := by by_contra hn; exact ht ⟨r,hr,hn⟩
      simp [k]
  · simp [not_nonempty_iff_eq_empty.mp hs]

omit [Fintype P] in
lemma common {E : P → Q → Prop} {z : P → ℂ} {u : Q → ℂ}
    (iz : Function.Injective z) (iu : Function.Injective u)
    (edge : ∀ x q, E x q → ‖z x-u q‖ = 1) (x y : P) (hn : x ≠ y) :
    (univ.filter (fun q => E x q ∧ E y q)).card ≤ 2 := by
  apply two _ u iu (z x+z y)
  intro q hq r hr
  obtain ⟨a,b⟩ := (mem_filter.mp hq).2
  obtain ⟨c,d⟩ := (mem_filter.mp hr).2
  exact (chord (iz.ne hn) (edge x q a) (edge y q b) (edge x r c) (edge y r d)).imp_left (fun e => iu e)

lemma counts (G : Graph P Q) :
    (∑ q, G.dq q * (G.dq q-1)) ≤ 2*(Fintype.card P : ℝ)^2 := by
  have eq (q : Q) :
      G.dq q * (G.dq q-1) = ∑ x, ∑ y, if x=y then 0 else G.a x q*G.a y q := by
    rw [Graph.dq,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sub,mul_one,mul_sum,sub_eq_iff_eq_add]
    conv_rhs => rhs; rw [←Edge.split (fun y => G.a y q) x]
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro y _
    by_cases h : x = y
    · subst y;by_cases k : G.edge x q <;> simp [Graph.a,k,bit]
    · simp [h,bit]
  simp_rw [eq]
  rw [sum_comm]
  have k (x : P) : (∑ q, ∑ y, if x=y then 0 else G.a x q*G.a y q) ≤ ∑ _y : P, (2:ℝ) := by
    rw [sum_comm]
    apply sum_le_sum
    intro y _
    by_cases h : x=y
    · simp [h]
    · simp only [ite_eq_right h];exact G.codegree x y h
  apply (sum_le_sum fun x _ => k x).trans_eq
  simp only [sum_const,card_univ,nsmul_eq_mul];ring

lemma pairBound (G : Graph P Q) (h : 0 < excess G.edge) :
    excess G.edge ^ 2 ≤ (Fintype.card Q : ℝ) * (2 * (Fintype.card P : ℝ)^2) := by
  let f := fun q => max 0 (G.dq q - 1)
  have low : excess G.edge ≤ ∑ q, f q := by
    rw [excess,totalG,←G.edges_col,show (Fintype.card Q : ℝ) = ∑ _q : Q, (1:ℝ) by simp,← sum_sub_distrib]
    exact sum_le_sum fun q _ => le_max_right _ _
  have e (q : Q) : f q ^2 ≤ G.dq q * (G.dq q-1) := by
    have z := G.dq_pos q
    rw [G.dq_card] at z
    have t : 1 ≤ G.dq q := by
      rw [G.dq_card]
      have k : 0 < (univ.filter (fun x => G.edge x q)).card := by exact_mod_cast z
      exact_mod_cast Nat.succ_le_of_lt k
    unfold f
    rw [max_eq_right (by linarith)]
    nlinarith
  have u := sum_mul_sq_le_sq_mul_sq univ (fun _ : Q => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at u
  exact (pow_le_pow_left₀ h.le low 2).trans
    (u.trans (mul_le_mul_of_nonneg_left ((sum_le_sum fun q _ => e q).trans (counts G)) (Nat.cast_nonneg _)))
end Pick

end RichCircles.Cuts.Arithmetic
end
