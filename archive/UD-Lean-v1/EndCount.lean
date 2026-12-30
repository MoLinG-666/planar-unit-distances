module
public import EndFan

@[expose] public section
noncomputable section
namespace RichCircles.Split
open Finset Cuts Walk Cuts.Arithmetic Filter
open scoped Classical
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}

lemma raw (G : Graph P Q) (f : P → Q → ℝ) :
    G.inc.E (fun e => f e.1 e.2)*G.edges = ∑ x, ∑ q, G.a x q * f x q := by
  change (∑ x, G.wp x * ∑ q, G.toQ x q * f x q) * G.edges = _
  simp only [mul_sum,←mul_assoc,G.backward,div_mul_eq_mul_div,←sum_div,div_mul_cancel₀ _ G.edge_pos.ne']

variable (G : Graph P Q) (B : P → Q → Prop)
omit [Nonempty P] in
lemma sizeEdgeP : (Fintype.card P:ℝ)*G.dP ≤ G.edges := by
  simpa [Graph.edges] using sum_le_sum (s := univ) (fun x _ => G.dx_low x)
omit [Nonempty P] in
lemma sizeEdgeQ : (Fintype.card Q:ℝ)*G.dQ ≤ G.edges := by
  simpa [G.edges_col] using sum_le_sum (s := univ) (fun q _ => G.dq_low q)

lemma plentiful (sub : ∀ x q, B x q → G.edge x q) (hd : 4112 ≤ G.dQ)
    (good : 3/4 ≤ G.inc.E (fun e => bit (B e.1 e.2))) :
    G.dP/8 ≤ ((columns G B).card:ℝ) := by
  let c := fun r => ((branch B r).card:ℝ)
  have low : (3/4)*G.edges ≤ (∑ r, c r) + (Fintype.card Q:ℝ)*514 := by
    have e := mul_le_mul_of_nonneg_right good G.edge_pos.le
    rw [raw G (fun x q => bit (B x q))] at e
    have b (r : P) : c r = ∑ q, bit (B r q ∧ rich B q) := (bcard _).symm
    simp_rw [b]
    apply e.trans
    rw [sum_comm,sum_comm (f := fun r q => bit (B r q ∧ rich B q)),
      show (Fintype.card Q:ℝ)*514 = ∑ _q : Q, (514:ℝ) by simp,←sum_add_distrib]
    apply sum_le_sum
    intro q _
    have eq (x : P) : G.a x q * bit (B x q) = bit (B x q) := by
      by_cases k : B x q
      · simp [Graph.a,sub x q k]
      · simp [bit_not k]
    simp_rw [eq]
    by_cases h : rich B q
    · simp [h]
    · simp only [h,and_false,bit_not (not_false),sum_const_zero,zero_add]
      unfold rich at h
      rw [bcard]
      exact_mod_cast (le_of_not_ge h)
  have up : (∑ x, c x) ≤ (Fintype.card P:ℝ)*(G.dP/4) +
      (columns G B).card*(2*(Fintype.card P:ℝ)) := by
    let D := 2*(Fintype.card P:ℝ)
    have a (r : P) : c r ≤ G.dP/4 + bit (r ∈ columns G B)*D := by
      by_cases h : r ∈ columns G B
      · rw [bit_of h,one_mul]
        refine le_trans ?_ (le_add_of_nonneg_left (div_nonneg G.posP.le (by norm_num)))
        apply le_trans _ (upperPoint G (by linarith) r)
        rw [G.dx_card]
        apply Nat.cast_le.mpr
        exact card_le_card (fun q hq => mem_filter.mpr ⟨mem_univ _,sub _ _ (mem_filter.mp hq).2.1⟩)
      · rw [bit_not h,zero_mul,add_zero]
        exact le_of_not_ge fun t => h (mem_filter.mpr ⟨mem_univ _,t⟩)
    apply (sum_le_sum fun r _ => a r).trans_eq
    rw [sum_add_distrib,←sum_mul,bcard]
    simp [D]
  have g := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (Fintype.card Q))
  apply le_of_mul_le_mul_left _ (Pick.size0 P)
  unfold Pick.size
  linarith only [g,sizeEdgeP G,sizeEdgeQ G,low,up,G.edge_pos]

theorem extract (l : Plane G) (sub : ∀ x q, B x q → G.edge x q)
    (hd : 4112 ≤ G.dQ) (hp : 2048 ≤ G.dP)
    (good : 3/4 ≤ G.inc.E (fun e => bit (B e.1 e.2)))
    {L : ℝ} (hl : 1 ≤ L) (bound : (Fintype.card P:ℝ) ≤ G.dP/16*L) (big : 6*L^depth ≤ G.dP/8) :
    ∃ A : Finset P, ∃ b : J → P, Function.Injective b ∧
      Detects (fun i : A => l.atP i) 256 ∧ ∀ i ∈ A, ∀ j, mark B i (b j) :=
  select l.atP (mark B) _ (div_pos G.posP (by norm_num)) hl bound (columns G B)
    (spread l B sub hp) (big.trans (plentiful G B sub hd good))

end RichCircles.Split
end
