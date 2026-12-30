module
public import QuantDepth

@[expose] public section
noncomputable section
namespace RichCircles.Quant
open Finset Split Cuts Walk
open scoped Classical
set_option maxHeartbeats 700000
variable {P Q : Type} [Fintype P] [Fintype Q] (G : Graph P Q)
    (ok : P → Q → P → Prop)

def success (r : P) := (G.centers r).E fun q =>
  (G.points q).E fun x => bit (ok x q r)

def candidates := univ.filter (fun r => 0.1 ≤ success G ok r)

variable [Nonempty P]

lemma many_candidates {k N : ℝ} (hk : 100 ≤ k) (hn : 0 < N)
    (hatom : ∀ r, G.wp r ≤ k^8/N) (hs : 0.2 ≤ G.μ.E (success G ok)) :
    N/k^9 ≤ ((candidates G ok).card:ℝ) := by
  let T := candidates G ok
  have k0 : 0 < k := by linarith
  have ma : G.μ.E (success G ok) ≤ G.μ.E (fun r => 0.1 + bit (r ∈ T)) := by
    apply G.μ.mono
    intro r
    by_cases h : r ∈ T
    · rw [bit_of h]
      exact ((G.centers r).le (fun q => (G.points q).le (fun x =>
        bit_le (ok x q r)))).trans (by norm_num)
    · rw [bit_not h,add_zero]
      exact le_of_not_ge fun hh => h (mem_filter.mpr ⟨mem_univ _,hh⟩)
  rw [G.μ.add,G.μ.const] at ma
  have mb : G.μ.E (fun r => bit (r ∈ T)) ≤ (T.card:ℝ)*(k^8/N) := by
    change ∑ r, G.wp r * bit (r ∈ T) ≤ _
    calc
      _ ≤ ∑ r, bit (r ∈ T) * (k^8/N) := by
        apply sum_le_sum
        intro r _
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hatom r) (bit_nn _)
      _ = _ := by rw [← sum_mul,bcard]; simp
  have h : 0.1 ≤ (T.card:ℝ)*(k^8/N) := by linarith only [ma,mb,hs]
  rw [←mul_div_assoc,le_div_iff₀ hn] at h
  rw [div_le_iff₀ (by positivity),pow_succ]
  change N ≤ (T.card:ℝ) * _
  rw [←mul_assoc]
  have hh := mul_le_mul_of_nonneg_left hk (show 0 ≤ (T.card:ℝ)*k^8 by positivity)
  linarith only [h,hh,hn]

/-- Only the required lower degree is changed. This lets us reuse the
qualitative polynomial avoidance argument on each column separately. -/
def weaker : Graph P Q :=
  { G with
    dP := G.dP/4
    posP := div_pos G.posP (by norm_num)
    lowP := fun x => (div_le_self G.posP.le (by norm_num)).trans (G.lowP x) }

def colEdges (r : P) (x : P) (q : Q) := G.edge x q ∧ (x = r ∨ ok x q r)

omit [Nonempty P] in
lemma branch_mass (hd : 10^90 ≤ G.dQ) (r : P) (hr : r ∈ candidates G ok) :
    r ∈ columns (weaker G) (colEdges G ok r) := by
  let B := colEdges G ok r
  let T := branch B r
  have m (q : Q) : G.a r q * (G.points q).E (fun x => bit (ok x q r)) ≤
      bit (q ∈ T) + G.a r q * 0.01 := by
    by_cases he : G.edge r q
    · have ha : G.a r q = 1 := by simp [Graph.a,he]
      rw [ha,one_mul,one_mul]
      by_cases hb : rich B q
      · have ht : q ∈ T := mem_filter.mpr ⟨mem_univ _,⟨he,Or.inl rfl⟩,hb⟩
        rw [bit_of ht]
        exact ((G.points q).le (fun x => bit_le (ok x q r))).trans (by norm_num)
      apply le_add_of_nonneg_of_le (bit_nn _) _
      change ∑ x, G.toP q x * bit (ok x q r) ≤ _
      calc
        _ ≤ ∑ x, bit (B x q)*(1/G.dQ) := by
          apply sum_le_sum
          intro x _
          by_cases hx : G.edge x q ∧ ok x q r
          · rw [bit_of hx.2,bit_of (show B x q from ⟨hx.1,Or.inr hx.2⟩),one_mul,mul_one]
            exact G.toP_le q x
          have zero : G.toP q x * bit (ok x q r) = 0 := by
            by_cases e : G.edge x q
            · rw [bit_not (fun h => hx ⟨e,h⟩),mul_zero]
            · simp [Graph.toP, Graph.a,e]
          rw [zero]
          exact mul_nonneg (bit_nn _) (by have := G.posQ; positivity)
        _ ≤ 0.01 := by
          rw [←sum_mul,bcard,←mul_div_assoc,mul_one,div_le_iff₀ G.posQ]
          have lt : ((univ.filter (fun x => B x q)).card:ℝ) < 514 := by
            exact_mod_cast (lt_of_not_ge hb)
          linarith
    · simp only [Graph.a, ite_eq_right he, zero_mul,add_zero,bit_nn]
  have z := sum_le_sum (s := univ) (fun q _ => m q)
  rw [sum_add_distrib,←sum_mul,bcard] at z
  simp only [filter_mem_eq_inter,univ_inter] at z
  have a := (mem_filter.mp hr).2
  change 0.1 ≤ ∑ q, G.a r q / G.dx r * (G.points q).E (fun x => bit (ok x q r)) at a
  simp_rw [div_mul_eq_mul_div] at a
  rw [←sum_div,le_div_iff₀ (G.dx_pos r)] at a
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  change G.dP/4/4 ≤ (T.card:ℝ)
  change _ ≤ (T.card:ℝ) + G.dx r*0.01 at z
  linarith only [z,a,G.dx_low r,G.posP]

omit [Nonempty P] in
lemma enlarge {z : P → XY} {d e : ℝ} {R T : P → P → Prop} {r : P}
    (a : enough z T e r) (h : d ≤ e) (b : ∀ x, T x r → R x r) : enough z R d r := by
  intro f hf hne
  apply (h.trans (a f hf hne)).trans
  apply Nat.cast_le.mpr
  exact card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, b x (mem_filter.mp hx).2.1,
    (mem_filter.mp hx).2.2⟩

/-- The model only needs a mean success probability. For a fixed column,
count the centres with at least 514 successful rows and use the fan bound.
This avoids any uniformity assumption on the distribution of witnesses. -/
theorem common_columns {k N : ℝ} (l : Plane G)
    (hk : 100 ≤ k) (n : (Fintype.card P:ℝ) ≤ N) (hn : k^(6*tStar^3) ≤ N)
    (hp : N/k^4 ≤ G.dP) (hbig : 8192 ≤ G.dP) (hq : 10^90 ≤ G.dQ)
    (hatom : ∀ r, G.wp r ≤ k^8/N) (hs : 0.2 ≤ G.μ.E (success G ok)) :
    ∃ A : Finset P, ∃ b : J → P, Function.Injective b ∧
      Split.Detects (fun i : A => l.atP i) 256 ∧
      ∀ i ∈ A, ∀ j, i ≠ b j ∧ ∃ q, G.edge i q ∧ G.edge (b j) q ∧ ok i q (b j) := by
  have k0 : 0 < k := by linarith
  have n0 : 0 < N := lt_of_lt_of_le (by positivity) hn
  have u : N/k^6 ≤ G.dP/4/16 := by
    have h := (div_le_iff₀ (by positivity : 0 < k^4)).mp hp
    rw [div_le_iff₀ (by positivity)]
    refine h.trans ?_
    rw [show k^6=k^2*k^4 by ring,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have w := mul_le_mul_of_nonneg_left (show 64 ≤ k^2 by nlinarith) G.posP.le
    linarith
  let R (x r : P) := x ≠ r ∧ ∃ q, G.edge x q ∧ G.edge r q ∧ ok x q r
  have e (r : P) (hr : r ∈ candidates G ok) : enough l.atP R (N/k^6) r := by
    let v : Plane (weaker G) := ⟨l.z,l.w,l.u,l.v,l.iz,l.iu,l.eq⟩
    have a := spread v (colEdges G ok r) (fun _ _ hh => hh.1)
      (show 2048 ≤ G.dP/4 by linarith) r (branch_mass G ok hq r hr)
    refine enlarge (T:=mark (colEdges G ok r)) (z:=l.atP) a u ?_
    rintro x ⟨ne,q,bx,br⟩
    exact ⟨ne,q,bx.1,br.1,bx.2.resolve_left ne⟩
  exact Split.select l.atP R (N/k^6) (by positivity) (L:=k^6)
    (one_le_pow₀ (by linarith)) (by rwa [div_mul_cancel₀ _ (by positivity)])
    _ e ((room_for_columns hk hn).trans (many_candidates G ok hk n0 hatom hs))

end RichCircles.Quant
end
