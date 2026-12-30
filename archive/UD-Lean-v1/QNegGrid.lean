module
public import QNegPoint

/-! Pass from scores on a single block to the actual incidence law. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Neg
open Cuts Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge Walk ActualGrid
open Finset
open scoped Classical
set_option maxHeartbeats 800000

variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] (G : Graph P Q)
    (π : Partition Q) (t : Joint (P ⊕ Q)) (A Y : P × Q → Prop)

def gaps : Test P Q := fun a _ => gap G π a.1 + gap G π a.2
def misses : Test P Q := fun a _ => G.inc.E (miss a)
def small : Test P Q := fun _ b =>
  min (G.inc.E (fun e => bit (event b e))) (G.inc.E (fun e => bit (¬event b e)))

lemma distance_mean (b : P × Q → Bool) :
    G.inc.E (distSq G π t) = gaps G π t b := by unfold distSq; rw [Law.add]; rfl

lemma first_grid (same : ∀ x y, (A x ↔ A y) ↔ (Y x ↔ Y y)) {α : ℝ} (ha : 0 ≤ α) :
    α*G.inc.E (fun e => max 0 (-w₁ G t e.1 e.2)) ≤ 2*G.inc.E (fun e => bit (A e)) +
      α^2*G.inc.E (distSq G π t) + 2*α*G.inc.E (miss t) + 2*α*Edge.failure G t.1 t.2 Y := by
  have eq : G.inc.E (loss₁ G π t) = G.inc.E (miss t) := Layout.groupAverage π G _
  rw [←eq]
  unfold Edge.failure
  simp only [G.byCenter]
  rw [←Law.scale,←Law.scale,←Law.scale,←Law.scale,←Law.scale,←Law.add,←Law.add,←Law.add]
  apply G.κ.mono
  intro q
  have h := pattern (fun x => t.1 (.inl x)) (fun x => t.2 (.inl x)) (t.1 (.inr q))
    (t.2 (.inr q)) (fun x => A (x,q)) (fun x => Y (x,q)) (fun x => bad t.1 t.2 Y (x,q))
    (fun x y => same _ _) (fun x h => not_not.mp h)
  exact block (G.points q)
    (r:=fun x => loss₁ G π t (x,q)) (d:=fun x => distSq G π t (x,q)) h ha
    (active:=fun _ => True) (fun h => (G.points q).mono fun x => h x trivial)
    (fun x => (G.group π (x,q)).nonneg fun j => bit_nn _)
    (fun x _ => first_err G π t x q)

omit [Nonempty P] in
lemma group_mono {x : P} {q : Q} (he : G.edge x q) {f g : Q → ℝ}
    (h : ∀ j, π.tag j = π.tag q → f j ≤ g j) :
    (G.group π (x,q)).E f ≤ (G.group π (x,q)).E g := by
  trans (G.group π (x,q)).E (fun j => min (f j) (g j))
  · exact le_of_eq (Layout.groupCongr π he fun j _ hj => (min_eq_left (h j hj)).symm)
  exact Law.mono _ fun _ => min_le_right _ _

lemma inc_mono {f g : P × Q → ℝ} (h : ∀ x q, G.edge x q → f (x,q) ≤ g (x,q)) :
    G.inc.E f ≤ G.inc.E g := by
  trans G.inc.E (fun j => min (f j) (g j))
  · exact le_of_eq (Layout.incCongr fun x q he => (min_eq_left (h x q he)).symm)
  exact Law.mono _ fun _ => min_le_right _ _

lemma second_grid (same : ∀ x y, (A x ↔ A y) ↔ (Y x ↔ Y y)) {α : ℝ} (ha : 0 ≤ α) :
    α*G.inc.E (fun e => max 0 (-w₂ G π t e.1 e.2)) ≤ 2*G.inc.E (fun e => bit (A e)) +
      α^2*G.inc.E (distSq G π t) + 2*α*G.inc.E (miss t) + 2*α*Edge.failure G t.1 t.2 Y := by
  have eq : G.inc.E (loss₂ G t) = G.inc.E (miss t) := by
    rw [G.byCenter,G.byCenter (miss t)]
    simp only [loss₂,Law.const]
  rw [←eq]
  unfold Edge.failure
  rw [←Layout.groupAverage π G (fun e => max 0 (-w₂ G π t e.1 e.2)),
    ←Layout.groupAverage π G (fun e => bit (A e)),←Layout.groupAverage π G (distSq G π t),
    ←Layout.groupAverage π G (loss₂ G t),←Layout.groupAverage π G (fun e => bit (bad t.1 t.2 Y e))]
  rw [←Law.scale,←Law.scale,←Law.scale,←Law.scale,←Law.scale,←Law.add,←Law.add,←Law.add]
  apply inc_mono G
  intro x q he
  let g := score (fun j => t.1 (.inr j)) (fun j => t.2 (.inr j))
  have h := pattern (fun j => t.1 (.inr j)) (fun j => t.2 (.inr j)) (t.1 (.inl x))
    (t.2 (.inl x)) (fun j => A (x,j)) (fun j => Y (x,j)) (fun j => bad t.1 t.2 Y (x,j))
    (fun j i => same _ _) (fun j h => by
      rw [eq_comm (a:=t.1 (.inr j)),eq_comm (a:=t.2 (.inr j))]
      exact not_not.mp h)
  have w (j : Q) (hj : π.tag j = π.tag q) : w₂ G π t x j = (G.group π (x,q)).E (g j) := by
    simp only [w₂,Graph.group,hj]; rfl
  have l : (G.group π (x,q)).E (fun j => max 0 (-w₂ G π t x j)) =
      (G.group π (x,q)).E (low (G.group π (x,q)) g) :=
    Layout.groupCongr π he fun j _ hj => by rw [w j hj]; rfl
  dsimp only
  rw [l]
  exact block (G.group π (x,q))
    (r:=fun j => loss₂ G t (x,j)) (d:=fun j => distSq G π t (x,j)) h ha
    (active:=fun j => π.tag j = π.tag q) (group_mono G π he)
    (fun j => (G.points j).nonneg fun z => bit_nn _)
    (fun j hj => by
      have h' := second_err G π t x j
      rw [w j hj] at h'
      exact h')


/-- The rarer global orientation can be used on every block. A block
where that orientation is heavy takes the constant weight. -/
lemma grid (n : Test P Q) (b : P × Q → Bool)
    {α : ℝ} (ha : 0 ≤ α)
    (hn : n = neg₁ G ∨ n = neg₂ G π) :
    α*n t b ≤ 2*small G t b + α^2*gaps G π t b + 2*α*misses G t b + 2*α*I G t b := by
  rw [←distance_mean]
  unfold small
  have bound (A : P × Q → Prop) (p : ∀ x y, (A x ↔ A y) ↔ (event b x ↔ event b y)) :
      α*n t b ≤ 2*G.inc.E (fun e => bit (A e)) +
      α^2*G.inc.E (distSq G π t) + 2*α*misses G t b + 2*α*I G t b := by
    rcases hn with rfl|rfl
    · exact first_grid G π t A _ p ha
    · exact second_grid G π t A _ p ha
  rcases le_total (G.inc.E (fun e => bit (event b e)))
      (G.inc.E (fun e => bit (¬event b e))) with h|h
  · rw [min_eq_left h]
    exact bound _ (fun _ _ => Iff.rfl)
  · rw [min_eq_right h]
    exact bound _ (fun _ _ => not_iff_not)

end RichCircles.Quant.Neg
end
