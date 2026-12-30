module

public import RichCircles.WalkGrids

/-! A grid can have infinitely many cells. Only the occupied ones enter the
square gap. The family of grids itself can have any index type. -/
@[expose] public section
noncomputable section
namespace RichCircles.Walk
open Finset
open scoped Classical
variable {P Q L : Type*} [Fintype P] [Fintype Q]

def occupied (f : P → L) (b : Q → L) : Finset L :=
  univ.image f ∪ univ.image b

namespace Graph
variable [Nonempty P] (G : Graph P Q)

theorem anyGrid {δ : ℝ} {π : Partition Q} (good : G.Good δ π) (f : P → L) (b : Q → L) :
    |G.paths π f b pathScore - (1/2) * G.inc.E (fun e => ∑ c ∈ occupied f b,
      (freq (G.points e.2) f c - freq (G.group π e) b c)^2)| ≤ 4 * δ := by
  let S := occupied f b
  let F : P → S := fun x => ⟨f x,mem_union_left _ (mem_image_of_mem f (mem_univ x))⟩
  let B : Q → S := fun q => ⟨b q,mem_union_right _ (mem_image_of_mem b (mem_univ q))⟩
  have hs : G.paths π F B pathScore = G.paths π f b pathScore := by
    simp only [paths,pathScore,eqScore,Subtype.ext_iff,F,B]
  have hg : G.squareGap π F B = G.inc.E (fun e => ∑ c ∈ occupied f b,
      (freq (G.points e.2) f c - freq (G.group π e) b c)^2) := by
    apply G.inc.congr
    intro e
    rw [← sum_coe_sort (occupied f b) (fun c => (freq (G.points e.2) f c - freq (G.group π e) b c)^2)]
    simp only [freq,eqScore,Subtype.ext_iff,F,B]
    rfl
  rw [← hs,← hg]
  exact G.gridEstimate π F B good

/-- Even a family with different alphabets at different indices can be
specified after the partition. The index type need not be finite. -/
theorem simultaneousFamily {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/2) (rep : 1/G.dQ ≤ δ^4/4) :
    ∃ π : Partition Q, (π.size : ℝ) ≤ (2 : ℝ) ^ (8 / δ^8 * Real.log (G.K + 1)) ∧
      G.Good δ π ∧
      ∀ (I : Type*) (A : I → Type*) (f : ∀ i, P → A i) (b : ∀ i, Q → A i) (i : I),
        |G.paths π (f i) (b i) pathScore -
          (1/2) * G.inc.E (fun e => ∑ c ∈ occupied (f i) (b i),
            (freq (G.points e.2) (f i) c - freq (G.group π e) (b i) c)^2)| ≤ 4*δ := by
  obtain ⟨π,hs,hg⟩ := G.fourEdgePartition hd hu rep
  exact ⟨π,hs,hg,fun _ _ f b i => G.anyGrid hg (f i) (b i)⟩

end Graph
end RichCircles.Walk
end
