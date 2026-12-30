module

public import RichCircles.WalkGraph

/-! Endpoint domination for the four-edge walk. The mass on X ≠ Y is
left unnormalized. Only the two endpoint draws on X = Y are replaced. -/
@[expose] public section
noncomputable section
namespace RichCircles.Walk.Graph
open Finset
open scoped Classical
variable {P Q : Type*} [Fintype P] [Fintype Q] [Nonempty P] (G : Graph P Q)

def middle : Law (P × P) := G.κ.mix fun q => (G.points q).prod (G.points q)
def diag (z : P × P) : ℝ := if z.1 = z.2 then 1 else 0
def ρ := G.middle.E diag

lemma middleSum (f : P × P → ℝ) :
    G.middle.E f = ∑ x, ∑ y, G.joint x y * f (x,y) := by
  change (∑ q, G.wq q * ∑ x, G.toP q x * ∑ y, G.toP q y * f (x,y)) = _
  simp only [mul_sum, ← mul_assoc, joint, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]

lemma rhoBound : G.ρ ≤ 1 / G.dQ := by
  change G.κ.E (fun q => (G.points q).E (fun x =>
    (G.points q).E (fun y => if x = y then 1 else 0))) ≤ _
  apply G.κ.le
  intro q
  apply (G.points q).le
  intro x
  change (∑ y, G.toP q y * (if x = y then 1 else 0)) ≤ _
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]
  exact G.toP_le q x

lemma rhoOne : G.ρ ≤ 1 := G.middle.le (by intro z; unfold diag; split <;> norm_num)

lemma restrictMiddle (f : P × P → ℝ) (hf : ∀ z, 0 ≤ f z) :
    G.middle.E (fun z => if z.1 = z.2 then 0 else f z) ≤
      G.K * (G.μ.prod G.μ).E f := by
  rw [G.middleSum]
  change (∑ x, ∑ y, G.joint x y * (if x = y then 0 else f (x,y))) ≤
    G.K * ∑ x, G.wp x * ∑ y, G.wp y * f (x,y)
  simp only [mul_sum]
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  by_cases e : x = y
  · rw [ite_eq_left e,mul_zero]
    exact mul_nonneg (zero_le_one.trans G.K_ge)
      (mul_nonneg (G.wp_nn x) (mul_nonneg (G.wp_nn y) (hf _)))
  · rw [ite_eq_right e]
    exact (mul_le_mul_of_nonneg_right (G.offDiagonal x y e) (hf _)).trans_eq (by ring)

def ends (z : P × P) := (G.centers z.1).prod (G.centers z.2)
def raw := G.middle.mix G.ends
def repaired := G.middle.mix fun z => if z.1 = z.2 then G.κ.prod G.κ else G.ends z

lemma repairedEval (f : Q × Q → ℝ) :
    G.repaired.E f = G.middle.E
      (fun z => if z.1 = z.2 then (G.κ.prod G.κ).E f else (G.ends z).E f) := by
  unfold repaired Law.mix
  apply G.middle.congr
  intro z
  by_cases he : z.1 = z.2 <;> simp [he]

lemma backPair (f : Q × Q → ℝ) :
    (G.μ.prod G.μ).E (fun z => (G.ends z).E f) = (G.κ.prod G.κ).E f := by
  simp only [ends,Law.prodEval]
  have swap (x : P) :
      G.μ.E (fun y => (G.centers x).E (fun a => (G.centers y).E (fun b => f (a,b)))) =
      (G.centers x).E (fun a => G.κ.E fun b => f (a,b)) := by
    simp_rw [← G.averageBack]
    change (∑ y, G.wp y * ∑ a, G.toQ x a * (G.centers y).E (fun b => f (a,b))) =
      ∑ a, G.toQ x a * ∑ y, G.wp y * (G.centers y).E (fun b => f (a,b))
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro y _
    ring
  simp_rw [swap]
  exact G.averageBack _

/-- The repaired endpoint law is bounded by (K+ρ) times the product
law in the sense of every nonnegative test function. -/
theorem domination (f : Q × Q → ℝ) (hf : ∀ z, 0 ≤ f z) :
    G.repaired.E f ≤ (G.K + G.ρ) * (G.κ.prod G.κ).E f := by
  have id : G.repaired.E f =
      G.middle.E (fun z => if z.1 = z.2 then 0 else (G.ends z).E f) +
      G.ρ * (G.κ.prod G.κ).E f := by
    rw [G.repairedEval,ρ,← G.middle.right,← G.middle.add]
    apply G.middle.congr
    intro z
    unfold diag
    split <;> simp
  rw [id,add_mul]
  apply add_le_add_left
  have h := G.restrictMiddle (fun z => (G.ends z).E f)
    (fun z => (G.ends z).nonneg hf)
  rw [G.backPair] at h
  exact h

lemma repairCost (r : Q → ℝ) (hr : ∀ q, |r q| ≤ 1) :
    G.raw.E (fun z => r z.1 * r z.2) ≤
    G.repaired.E (fun z => r z.1 * r z.2) + G.ρ := by
  rw [G.repairedEval,ρ,← G.middle.add]
  apply G.middle.mono
  intro z
  unfold diag
  by_cases he : z.1 = z.2
  · rw [ite_eq_left he,ite_eq_left he,Law.prodSplit]
    refine (G.ends z).le ?_
    intro w
    have hm := mul_le_mul (hr w.1) (hr w.2) (abs_nonneg _) zero_le_one
    rw [← abs_mul,one_mul] at hm
    exact ((le_abs_self _).trans hm).trans (le_add_of_nonneg_left (mul_self_nonneg _))
  · simp [he]

end RichCircles.Walk.Graph
end
