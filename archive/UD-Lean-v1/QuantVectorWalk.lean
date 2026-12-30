module
public import RichCircles.WalkGroups
public import Mathlib.Analysis.InnerProductSpace.Basic
public import QuantNumBase

/-! The centre means are expanded over two endpoints of a length-two walk.
A point with many correlated partners is found by a weighted average over
the first point and an unweighted sum over the second. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Vector
open Walk Finset
open scoped Classical RealInnerProductSpace
variable {P Q H : Type} [Fintype P] [Fintype Q] [Nonempty P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (G : Graph P Q)

omit [Nonempty P] in
def mean (X : P → H) (q : Q) := ∑ x, G.toP q x • X x

def energy (X : P → H) := G.μ.E fun x => ‖X x‖^2
def cost (X : P → H) := G.κ.E fun q => ‖mean G X q‖^2

lemma expansion (X : P → H) :
    cost G X = ∑ x, ∑ y, G.joint x y * ⟪X x,X y⟫ := by
  change (∑ q, G.wq q * ‖mean G X q‖^2) = _
  simp only [mean, ← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, Graph.joint, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun q _ => by rw [real_inner_comm]

lemma joint_nonneg (x y : P) : 0 ≤ G.joint x y :=
  sum_nonneg fun q _ => mul_nonneg (mul_nonneg (G.wq_nn q) (G.toP_nn q x)) (G.toP_nn q y)

omit [Nonempty P] in
lemma joint_symm (x y : P) : G.joint x y = G.joint y x :=
  sum_congr rfl fun _ _ => by ring

lemma joint_mass (x : P) : ∑ y, G.joint x y = G.wp x := by
  unfold Graph.joint
  rw [sum_comm]
  simp only [← mul_sum, G.toP_mass, mul_one, G.forward, ← sum_div]
  rfl

lemma joint_cap (x y : P) (cap : ℝ) (h : ∑ q, G.a x q * G.a y q ≤ cap) :
    G.joint x y ≤ cap / (G.edges * G.dQ) := by
  have hp := G.edge_pos
  have hq := G.posQ
  apply le_trans _ (div_le_div_of_nonneg_right h (mul_pos hp hq).le)
  rw [sum_div]
  apply sum_le_sum
  intro q _
  rw [G.forward,Graph.toP,div_mul_div_comm]
  exact div_le_div_of_nonneg_left (mul_nonneg (G.a_nn x q) (G.a_nn y q))
    (mul_pos hp hq) (mul_le_mul_of_nonneg_left (G.dq_low q) hp.le)

lemma joint_diag (x : P) : G.joint x x ≤ G.wp x / G.dQ := by
  rw [Graph.wp, show G.dx x / G.edges / G.dQ = G.dx x / (G.edges * G.dQ) by ring]
  have h : ∑ q, G.a x q * G.a x q ≤ G.dx x := by
    exact sum_le_sum fun q _ => by unfold Graph.a; split <;> norm_num
  simpa only [one_mul, mul_one] using joint_cap G x x _ h

lemma joint_off {N k : ℝ} (hn : 0 < N) (hk : 0 < k)
    (hp : N/k^4 ≤ G.dP) (hq : 2 ≤ G.dQ) (x y : P) (h : x ≠ y) :
    G.joint x y ≤ (k^4/N) * G.wp x := by
  have hd := G.edge_pos
  have hq' := G.posQ
  refine (joint_cap G x y _ (G.codegree x y h)).trans ?_
  have h1 := (div_le_iff₀ (by positivity : 0 < k^4)).mp (hp.trans (G.dx_low x))
  rw [Graph.wp,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 := mul_le_mul h1 hq (by norm_num) (mul_nonneg (G.dx_pos x).le (by positivity))
  linarith only [mul_le_mul_of_nonneg_left h2 hd.le]

def hit (r X : P → H) (t : ℝ) (x y : P) : Prop :=
  x ≠ y ∧ ‖r x‖ * ‖r y‖ / t < ⟪X x,X y⟫

def gain (r X : P → H) (t : ℝ) (x y : P) :=
  if hit r X t x y then ‖r x‖^2 else 0

private def share (r X : P → H) (t : ℝ) (x y : P) :=
  ‖r x‖^2 / t + (if x = y then ‖r x‖^2 else 0) + gain r X t x y

omit [Fintype P] [Nonempty P] in
private lemma share_bound (r X : P → H) (hle : ∀ x, ‖X x‖ ≤ ‖r x‖)
    (t : ℝ) (ht : 0 < t) (x y : P) :
    2 * ⟪X x,X y⟫ ≤ share r X t x y + share r X t y x := by
  have hs : 2 * ⟪X x,X y⟫ ≤ ‖r x‖^2 + ‖r y‖^2 := by
    have h := sq_nonneg ‖X x - X y‖
    rw [norm_sub_sq_real] at h
    linarith only [h,pow_le_pow_left₀ (norm_nonneg _) (hle x) 2,
      pow_le_pow_left₀ (norm_nonneg _) (hle y) 2]
  have pos (z : P) : 0 ≤ ‖r z‖^2 / t := by positivity
  have symm : hit r X t y x ↔ hit r X t x y := by
    rw [hit,hit,ne_comm,real_inner_comm,mul_comm]
  unfold share gain
  by_cases he : x = y
  · subst y
    simp only [ite_true,hit,ne_eq,not_true_eq_false,false_and,ite_false]
    linarith only [hs,pos x]
  by_cases h : hit r X t x y
  · rw [ite_eq_right he,ite_eq_right (Ne.symm he),ite_eq_left h,ite_eq_left (symm.mpr h)]
    linarith only [hs,pos x,pos y]
  rw [ite_eq_right he,ite_eq_right (Ne.symm he),ite_eq_right h,ite_eq_right (mt symm.mp h)]
  have hu : ⟪X x,X y⟫ ≤ ‖r x‖ * ‖r y‖ / t := le_of_not_gt (fun z => h ⟨he,z⟩)
  have ha : 2*(‖r x‖*‖r y‖) ≤ ‖r x‖^2+‖r y‖^2 := by nlinarith [sq_nonneg (‖r x‖-‖r y‖)]
  have hb := div_le_div_of_nonneg_right ha ht.le
  rw [add_div,mul_div_assoc] at hb
  linarith only [hu,hb]

private lemma cost_share (r X : P → H) (hle : ∀ x, ‖X x‖ ≤ ‖r x‖)
    (t : ℝ) (ht : 0 < t) :
    cost G X ≤ ∑ x, ∑ y, G.joint x y * share r X t x y := by
  have h := sum_le_sum (s:=univ) (fun x _ => sum_le_sum (s:=univ) fun y _ =>
    mul_le_mul_of_nonneg_left (share_bound r X hle t ht x y) (joint_nonneg G x y))
  have hs : ∑ x, ∑ y, G.joint x y * share r X t y x =
      ∑ x, ∑ y, G.joint x y * share r X t x y := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [joint_symm G]
  simp only [mul_left_comm (G.joint _ _) 2,mul_add,sum_add_distrib,← mul_sum,hs] at h
  rw [expansion]
  linarith only [h]

/-- If the cost is too high, one direction captures a definite fraction
of the original energy. No regularity assumption on point degrees is used. -/
theorem pivot {N k : ℝ} (hn : 0 < N) (hk : 0 < k)
    (hp : N/k^4 ≤ G.dP) (hq : 2 ≤ G.dQ) (np : (Fintype.card P : ℝ) ≤ N)
    (r X : P → H) (hle : ∀ x, ‖X x‖ ≤ ‖r x‖) (t : ℝ) (ht : 0 < t)
    (bad : energy G r / G.dQ + 2 * (energy G r / t) < cost G X) :
    ∃ y, energy G r / (k^4*t) < G.μ.E (fun x => gain r X t x y) := by
  by_contra! small
  have hg (x y : P) : G.joint x y * gain r X t x y ≤
      (k^4/N) * (G.wp x * gain r X t x y) := by
    unfold gain
    split
    · rename_i h
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (joint_off G hn hk hp hq x y h.1) (sq_nonneg _)
    · simp
  have h := cost_share G r X hle t ht
  unfold share at h
  simp only [mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true,
    ← sum_mul,joint_mass] at h
  have hc : ∑ x, G.wp x * (‖r x‖^2 / t) = energy G r / t := by
    simp only [mul_div_assoc',← sum_div]
    rfl
  have hd : ∑ x, G.joint x x * ‖r x‖^2 ≤ energy G r / G.dQ := by
    refine (sum_le_sum (s:=univ) (fun x _ =>
      mul_le_mul_of_nonneg_right (joint_diag G x) (sq_nonneg ‖r x‖))).trans_eq ?_
    simp only [div_mul_eq_mul_div,← sum_div]
    rfl
  have ha : 0 ≤ energy G r := G.μ.nonneg fun _ => sq_nonneg _
  have hm : ∑ x, ∑ y, G.joint x y * gain r X t x y ≤ energy G r / t := by
    refine (sum_le_sum fun x _ => sum_le_sum fun y _ => hg x y).trans ?_
    rw [sum_comm]
    simp only [← mul_sum]
    have s : ∑ y, G.μ.E (fun x => gain r X t x y) ≤ N * (energy G r / (k^4*t)) := by
      refine (sum_le_sum (s := univ) fun y _ => small y).trans ?_
      rw [sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right np (by positivity)
    exact (mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ k^4/N)).trans_eq (by field_simp)
  linarith only [bad,h,hc,hd,hm]

end RichCircles.Quant.Vector
end
