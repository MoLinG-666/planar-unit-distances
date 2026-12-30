module

public import RichCircles.WalkSigns

/-! One partition for the whole family of grids, with the same error for
arbitrary finite label sets on the two sides. -/
@[expose] public section
noncomputable section
namespace RichCircles.Walk.Graph
open Finset
variable {P Q L : Type*} [Fintype P] [Fintype Q] [Nonempty P] (G : Graph P Q)
variable [Fintype L] (π : Partition Q) (f : P → L) (b : Q → L)

lemma recoverScore :
    (signs L).E (fun z => G.paths π (sign z ∘ f) (sign z ∘ b) signed) =
      G.paths π f b pathScore := by
  unfold paths
  rw [signSwap G.inc]
  apply G.inc.congr
  intro e
  rw [Law.scale,Law.add,signSwap (G.points e.2),signSwap (G.group π e)]
  simp only [Function.comp_apply,signScore]

def squareGap :=
  G.inc.E (fun e => ∑ c, (freq (G.points e.2) f c - freq (G.group π e) b c)^2)

lemma recoverGap :
    (signs L).E (fun z => G.inc.E
      (fun e => (G.m (sign z ∘ f) e.2 - G.n π (sign z ∘ b) e)^2)) =
    G.squareGap π f b := by
  rw [signSwap G.inc,squareGap]
  apply G.inc.congr
  intro e
  simp only [m,n,signMean,← sum_sub_distrib,← mul_sub]
  exact signSquares (fun c => freq (G.points e.2) f c - freq (G.group π e) b c)

/-- The two-path estimate follows for any fixed good partition. -/
theorem gridEstimate {δ : ℝ} (good : G.Good δ π) :
    |G.paths π f b pathScore - (1/2) * G.squareGap π f b| ≤ 4 * δ := by
  rw [← G.recoverScore π f b,← G.recoverGap π f b,← Law.scale,← Law.sub]
  apply le_trans ((signs L).absE _)
  apply (signs L).le
  intro z
  exact G.signedEstimate good (sign z ∘ f) (sign z ∘ b)
    (fun x => signBound z (f x)) (fun q => signBound z (b q))

/-- Sections 3 and 4 with the order of choice explicit. The grid, its label
type, and both labellings may depend on the already chosen partition. -/
theorem simultaneousGrids {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/2)
    (rep : 1/G.dQ ≤ δ^4/4) :
    ∃ part : Partition Q, (part.size : ℝ) ≤ (2 : ℝ) ^ (8 / δ^8 * Real.log (G.K + 1)) ∧
      G.Good δ part ∧
      ∀ (A : Type*) [Fintype A] (pointLabel : P → A) (centerLabel : Q → A),
        |G.paths part pointLabel centerLabel pathScore -
          (1/2) * G.inc.E (fun e => ∑ c,
            (freq (G.points e.2) pointLabel c - freq (G.group part e) centerLabel c)^2)| ≤ 4*δ := by
  obtain ⟨part,hs,hg⟩ := G.fourEdgePartition hd hu rep
  exact ⟨part,hs,hg,fun _ _ l r => G.gridEstimate part l r hg⟩

end RichCircles.Walk.Graph
end
