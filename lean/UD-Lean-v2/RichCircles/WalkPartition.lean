module

public import RichCircles.WalkRefinement

/-! The four-edge walk lemma. The existential quantifier for the partition
precedes every universal quantifier for the point tests or grid labellings. -/
@[expose] public section
noncomputable section
namespace RichCircles.Walk.Graph
open Real (log)
variable {P Q : Type*} [Fintype P] [Fintype Q] [Nonempty P] (G : Graph P Q)

def exponent (δ : ℝ) := 8 / δ ^ 8 * log (G.K + 1)

lemma stateSize {n : ℕ} {π : Partition Q} {δ : ℝ} (hd : 0 < δ) (st : G.State δ n π) :
    (π.size : ℝ) ≤ (2 : ℝ) ^ G.exponent δ := by
  rw [st.1,Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (G.stateBound hd st)

/-- Section 3 of the draft. The partition is chosen once, and the
L¹ estimate is valid for every real point function bounded by one. -/
theorem fourEdgePartition {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/2)
    (rep : 1/G.dQ ≤ δ^4/4) :
    ∃ π : Partition Q, (π.size : ℝ) ≤ (2 : ℝ) ^ (8 / δ^8 * log (G.K + 1)) ∧
      ∀ g : P → ℝ, (∀ x, |g x| ≤ 1) →
        G.κ.E (fun q => |G.m g q - π.mean G.κ (G.m g) (π.tag q)|) ≤ 2*δ := by
  change ∃ π : Partition Q, (π.size : ℝ) ≤ (2 : ℝ) ^ G.exponent δ ∧ G.Good δ π
  by_contra hn
  have all (n : ℕ) : ∃ π, G.State δ n π := by
    induction n with
    | zero => exact ⟨_,G.initial δ⟩
    | succ n ih =>
      obtain ⟨π,st⟩ := ih
      have bad : ¬ G.Good δ π := fun good => hn ⟨π,G.stateSize hd st,good⟩
      obtain ⟨b,hb⟩ := G.refineStep hd hu rep st bad
      exact ⟨π.splitBy b,hb⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (G.exponent δ)
  obtain ⟨π,st⟩ := all n
  exact (not_le_of_gt hn) (G.stateBound hd st)

/-- Any grid or threshold gives a labelling ℓ. A bounded score on those labels
can be chosen after the partition, with no bound on the size of the label type. -/
theorem simultaneousTests {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/2)
    (rep : 1/G.dQ ≤ δ^4/4) :
    ∃ π : Partition Q, (π.size : ℝ) ≤ (2 : ℝ) ^ G.exponent δ ∧
      G.Good δ π ∧
      ∀ (L : Type*) (ℓ : P → L) (score : L → ℝ), (∀ a, |score a| ≤ 1) →
        π.error G.κ (G.m (score ∘ ℓ)) ≤ 2*δ := by
  obtain ⟨π,sz,hπ⟩ := G.fourEdgePartition hd hu rep
  exact ⟨π,sz,hπ,fun _ ℓ score hs => hπ (score ∘ ℓ) (fun x => hs (ℓ x))⟩

end RichCircles.Walk.Graph
end
