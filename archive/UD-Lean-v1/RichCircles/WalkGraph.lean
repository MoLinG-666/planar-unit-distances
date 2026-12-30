module

public import RichCircles.WalkLaw

/-! The finite incidence graph, with no regularity or equal-degree assumption. -/
@[expose] public section
noncomputable section
namespace RichCircles.Walk
open Finset
open scoped Classical

variable {P Q : Type*} [Fintype P] [Fintype Q]

/-- The two sides are the active vertices. Degree lower bounds may be real.
For two distinct points there are at most two common centres. -/
structure Graph (P Q : Type*) [Fintype P] [Fintype Q] where
  edge : P → Q → Prop
  dP : ℝ
  dQ : ℝ
  posP : 0 < dP
  posQ : 0 < dQ
  lowP : ∀ x, dP ≤ ((univ.filter (fun q => edge x q)).card : ℝ)
  lowQ : ∀ q, dQ ≤ ((univ.filter (fun x => edge x q)).card : ℝ)
  common : ∀ x y, x ≠ y → (univ.filter (fun q => edge x q ∧ edge y q)).card ≤ 2

namespace Graph
variable (G : Graph P Q)

def a (x : P) (q : Q) : ℝ := if G.edge x q then 1 else 0
def dx (x : P) := ∑ q, G.a x q
def dq (q : Q) := ∑ x, G.a x q
def edges := ∑ x, G.dx x
def K := max 1 (2 * G.edges / (G.dP ^ 2 * G.dQ))

lemma dx_card (x : P) : G.dx x = ((univ.filter (fun q => G.edge x q)).card : ℝ) := by
  simp only [dx,a,sum_boole]

lemma dq_card (q : Q) : G.dq q = ((univ.filter (fun x => G.edge x q)).card : ℝ) := by
  simp only [dq,a,sum_boole]

lemma a_nn (x : P) (q : Q) : 0 ≤ G.a x q := by unfold a; split <;> norm_num
lemma dx_low (x : P) : G.dP ≤ G.dx x := (G.dx_card x).symm ▸ G.lowP x
lemma dq_low (q : Q) : G.dQ ≤ G.dq q := (G.dq_card q).symm ▸ G.lowQ q
lemma dx_pos (x : P) : 0 < G.dx x := G.posP.trans_le (G.dx_low x)
lemma dq_pos (q : Q) : 0 < G.dq q := G.posQ.trans_le (G.dq_low q)
lemma edges_col : ∑ q, G.dq q = G.edges := by unfold edges dx dq; rw [sum_comm]
lemma K_ge : 1 ≤ G.K := le_max_left _ _

lemma codegree (x y : P) (hne : x ≠ y) : ∑ q, G.a x q * G.a y q ≤ 2 := by
  calc
    _ = ∑ q, if G.edge x q ∧ G.edge y q then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro q _
      by_cases h : G.edge x q <;> simp [a,h]
    _ ≤ 2 := by rw [sum_boole]; exact_mod_cast G.common x y hne

def toP (q : Q) (x : P) := G.a x q / G.dq q
def toQ (x : P) (q : Q) := G.a x q / G.dx x

lemma toP_nn (q : Q) (x : P) : 0 ≤ G.toP q x := div_nonneg (G.a_nn x q) (G.dq_pos q).le
lemma toQ_nn (x : P) (q : Q) : 0 ≤ G.toQ x q := div_nonneg (G.a_nn x q) (G.dx_pos x).le
lemma toP_mass (q : Q) : ∑ x, G.toP q x = 1 := by
  simp only [toP,div_eq_mul_inv,← sum_mul]
  exact mul_inv_cancel₀ (G.dq_pos q).ne'
lemma toQ_mass (x : P) : ∑ q, G.toQ x q = 1 := by
  simp only [toQ,div_eq_mul_inv,← sum_mul]
  exact mul_inv_cancel₀ (G.dx_pos x).ne'

def points (q : Q) : Law P := Law.weighted _ (G.toP_nn q) (G.toP_mass q)
def centers (x : P) : Law Q := Law.weighted _ (G.toQ_nn x) (G.toQ_mass x)

lemma toP_le (q : Q) (x : P) : G.toP q x ≤ 1 / G.dQ := by
  apply div_le_div₀ (by norm_num) _ G.posQ (G.dq_low q)
  unfold a
  split <;> norm_num

variable [Nonempty P]

lemma edge_pos : 0 < G.edges := sum_pos (fun x _ => G.dx_pos x) univ_nonempty

def wp (x : P) := G.dx x / G.edges
def wq (q : Q) := G.dq q / G.edges

lemma wp_nn (x : P) : 0 ≤ G.wp x := (div_pos (G.dx_pos x) G.edge_pos).le
lemma wq_nn (q : Q) : 0 ≤ G.wq q := (div_pos (G.dq_pos q) G.edge_pos).le
lemma wp_mass : ∑ x, G.wp x = 1 := by
  simp only [wp,div_eq_mul_inv,← sum_mul]
  exact mul_inv_cancel₀ G.edge_pos.ne'
lemma wq_mass : ∑ q, G.wq q = 1 := by
  simp only [wq,div_eq_mul_inv,← sum_mul,G.edges_col]
  exact mul_inv_cancel₀ G.edge_pos.ne'

def μ : Law P := Law.weighted _ G.wp_nn G.wp_mass
def κ : Law Q := Law.weighted _ G.wq_nn G.wq_mass

lemma forward (x : P) (q : Q) : G.wq q * G.toP q x = G.a x q / G.edges := by
  have h := G.dq_pos q
  have e := G.edge_pos
  unfold wq toP
  field_simp

lemma backward (x : P) (q : Q) : G.wp x * G.toQ x q = G.a x q / G.edges := by
  have h := G.dx_pos x
  have e := G.edge_pos
  unfold wp toQ
  field_simp

/-- Both conditional samplings give exactly the uniform edge law. -/
lemma transpose (f : P → Q → ℝ) :
    G.κ.E (fun q => (G.points q).E (fun x => f x q)) =
    G.μ.E (fun x => (G.centers x).E (f x)) := by
  change (∑ q, G.wq q * ∑ x, G.toP q x * f x q) = ∑ x, G.wp x * ∑ q, G.toQ x q * f x q
  simp only [mul_sum,← mul_assoc,G.forward,G.backward]
  rw [sum_comm]

lemma averageBack (f : Q → ℝ) :
    G.μ.E (fun x => (G.centers x).E f) = G.κ.E f := by
  simpa only [Law.const] using (G.transpose (fun _ q => f q)).symm

/-- The law of the two points in the middle of the four-edge walk. -/
def joint (x y : P) := ∑ q, G.wq q * G.toP q x * G.toP q y

lemma offDiagonal (x y : P) (hne : x ≠ y) :
    G.joint x y ≤ G.K * (G.wp x * G.wp y) := by
  have hE := G.edge_pos
  have hP := G.posP
  have hQ := G.posQ
  have hxy : G.dP ^ 2 ≤ G.dx x * G.dx y := by
    rw [sq]; exact mul_le_mul (G.dx_low x) (G.dx_low y) hP.le (G.dx_pos x).le
  calc
    G.joint x y ≤ ∑ q, (G.a x q * G.a y q) * (G.edges * G.dQ)⁻¹ := by
      apply sum_le_sum
      intro q _
      rw [G.forward, toP, div_mul_div_comm, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (mul_nonneg (G.a_nn x q) (G.a_nn y q))
        (mul_pos hE hQ) (mul_le_mul_of_nonneg_left (G.dq_low q) hE.le)
    _ ≤ 2 * (G.edges * G.dQ)⁻¹ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (G.codegree x y hne) (by positivity)
    _ = (2 * G.edges / (G.dP^2 * G.dQ)) * (G.dP^2 / (G.edges * G.edges)) := by
      field_simp
    _ ≤ G.K * (G.wp x * G.wp y) := by
      rw [show G.wp x * G.wp y = G.dx x * G.dx y / (G.edges * G.edges) from div_mul_div_comm ..]
      exact mul_le_mul (le_max_right _ _) (div_le_div_of_nonneg_right hxy (by positivity))
        (by positivity) (zero_le_one.trans G.K_ge)

end Graph
end RichCircles.Walk
end
