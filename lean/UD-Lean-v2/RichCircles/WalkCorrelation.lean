module

public import RichCircles.WalkRepair

/-! The two branches of the four-edge walk are independent given the middle
centre. The same endpoint law works for every step of the refinement. -/
@[expose] public section
noncomputable section
namespace RichCircles.Walk.Graph
open Finset
variable {P Q : Type*} [Fintype P] [Fintype Q] [Nonempty P] (G : Graph P Q)

def m (g : P → ℝ) (q : Q) := (G.points q).E g
def back (r : Q → ℝ) (x : P) := (G.centers x).E r

lemma adjoint (r : Q → ℝ) (f : P → ℝ) :
    G.κ.E (fun q => r q * G.m f q) = G.μ.E (fun x => f x * G.back r x) := by
  have h := G.transpose (fun x q => f x * r q)
  simp only [Law.right, Law.scale] at h
  simpa only [m,back,mul_comm] using h

lemma branchSquare (r : Q → ℝ) :
    G.raw.E (fun z => r z.1 * r z.2) =
      G.κ.E (fun q => G.m (G.back r) q ^ 2) := by
  change G.κ.E (fun q => ((G.points q).prod (G.points q)).E
    (fun z => ((G.centers z.1).prod (G.centers z.2)).E (fun w => r w.1 * r w.2))) = _
  simp only [Law.prodSplit,m,sq]
  apply G.κ.congr
  intro q
  exact (G.points q).prodSplit (G.points q) (G.back r) (G.back r)

theorem walkCorrelation {δ : ℝ} (hδ : 0 < δ)
    (r : Q → ℝ) (hr : ∀ q, |r q| ≤ 1) (g : P → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (witness : δ < G.κ.E (fun q => r q * G.m g q)) :
    δ ^ 4 - 1 / G.dQ ≤ G.repaired.E (fun z => r z.1 * r z.2) := by
  rw [G.adjoint] at witness
  have h1 : δ^2 ≤ G.μ.E (fun x => G.back r x ^ 2) :=
    (pow_le_pow_left₀ hδ.le witness.le 2).trans (G.μ.cs g (G.back r) hg)
  have h2 := G.κ.cs r (G.m (G.back r)) hr
  rw [G.adjoint] at h2
  have hh : δ^4 ≤ G.raw.E (fun z => r z.1 * r z.2) := by
    rw [G.branchSquare, show δ ^ 4 = (δ ^ 2) ^ 2 by ring]
    refine (pow_le_pow_left₀ (sq_nonneg _) h1 2).trans ?_
    simpa only [sq] using h2
  linarith only [hh,G.repairCost r hr,G.rhoBound]

end RichCircles.Walk.Graph
end
