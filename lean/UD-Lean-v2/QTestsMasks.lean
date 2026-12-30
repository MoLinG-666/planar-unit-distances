module
public import QTestsCost

/-! Orthogonal splitting of the minority label into marked and
unmarked parts, with point and centre mean-square estimates. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Tests
open Walk Cuts Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge
open scoped Classical RealInnerProductSpace
set_option maxHeartbeats 850000
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
    (m : Reduction.Model G)

def picked (b : Bool) (y : P ⊕ Q) : Vec P Q :=
  entry (samples m false) (fun i => i y) (fun i => bit (mask G i y = b))

lemma picked_sq (b : Bool) (y : P ⊕ Q) :
    ‖picked m b y‖^2 = (samples m false).E (fun i => bit (mask G i y = b)) := by
  rw [←real_inner_self_eq_norm_sq,picked,entry_inner]
  apply Mass.cong
  intro i
  by_cases h : mask G i y = b <;> simp [bit,h]

lemma picked_max (b : Bool) (y : P ⊕ Q) :
    ‖picked m b y‖^2 ≤ (m.S + 1)/tau := by
  rw [picked_sq]
  exact ((samples m false).mono (fun i => bit_le (mask G i y = b))).trans (samples_size m false)

lemma picked_add (y : P ⊕ Q) :
    picked m true y + picked m false y = basis (samples m false) y := by
  ext ⟨i,j⟩
  cases h : mask G i y <;> simp [picked,entry,basis,base,h,bit]

lemma picked_nn (p : P) (q : Q) :
    0 ≤ ⟪picked m false (.inl p),picked m false (.inr q)⟫ := by
  rw [picked,picked,entry_inner]
  exact Mass.nn _ fun _ => mul_nonneg (mul_nonneg (bit_nn _) (bit_nn _)) (bit_nn _)

lemma picked_zero (p : P) (q : Q) (h : G.edge p q) :
    ⟪picked m false (.inl p),picked m false (.inr q)⟫ = 0 := by
  rw [picked,picked,entry_inner]
  refine Eq.trans (Mass.cong _ (g:=fun _ => 0) ?_) (by rw [Mass.const,zero_mul])
  intro i
  by_cases he : i (.inl p) = i (.inr q)
  · rcases covers_mask G i p q h he with t|t <;> simp [bit,t]
  · simp [bit,he]

lemma integrated_mass (Ω : Mass (PartitionBits (P ⊕ Q)))
    (b : PartitionBits (P ⊕ Q) → P ⊕ Q → Prop) :
    G.μ.E (fun x => Ω.E fun i => bit (b i (.inl x))) +
    G.κ.E (fun q => Ω.E fun i => bit (b i (.inr q))) =
    Ω.E (fun i => Edge.mass G (fun x => b i (.inl x)) (fun q => b i (.inr q))) := by
  simp only [massEq,Mass.add]
  rw [swap_mass Ω G.μ (fun i x => bit (b i (.inl x))),
    swap_mass Ω G.κ (fun i q => bit (b i (.inr q)))]

lemma picked_avg (h : Tail.High G) :
    G.μ.E (fun p => ‖picked m true (.inl p)‖^2) ≤ 35*(m.S+1) ∧
    G.κ.E (fun q => ‖picked m true (.inr q)‖^2) ≤ 35*(m.S+1) := by
  have k : G.μ.E (fun p => ‖picked m true (.inl p)‖^2) +
      G.κ.E (fun q => ‖picked m true (.inr q)‖^2) ≤ 35*(m.S+1) := by
    simp only [picked_sq]
    rw [integrated_mass (G:=G) _ (fun i x => mask G i x)]
    exact masked_bound m h
  exact ⟨(le_add_of_nonneg_right (G.κ.nonneg fun _ => sq_nonneg _)).trans k,
    (le_add_of_nonneg_left (G.μ.nonneg fun _ => sq_nonneg _)).trans k⟩

lemma reduced_avg (h : Tail.High G) :
    G.κ.E (fun q => ‖reduced (samples m true) (QWin.dom G) (.inr q)‖^2) ≤ 36*(m.S+1) := by
  let b := fun (i : PartitionBits (P ⊕ Q)) (y : P ⊕ Q) => i y ≠ QWin.dom G i
  have z := integrated_mass (G:=G) (samples m true) b
  have h₁ := (le_add_of_nonneg_left (G.μ.nonneg
    fun x => (samples m true).nn fun i => bit_nn (b i (.inl x)))).trans (z.le.trans (total_ell m h))
  simp only [reduced_sq,Law.scale]
  unfold b at h₁
  linarith only [h₁,S_nn m]

end RichCircles.Quant.Tests
end
