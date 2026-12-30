module
public import QuantVectorWalk

/-! Conditional vectors for the centre marginal. An unused label has
conditional vector zero. It has zero contribution to every average. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Vector
open Walk Finset
open scoped Classical RealInnerProductSpace
variable {P Q H : Type} [Fintype P] [Fintype Q] [Nonempty P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (G : Graph P Q) (π : Partition Q)

def conditional (v : Q → H) (a : π.Label) :=
  (G.κ.E (π.ind a))⁻¹ • (∑ q, (G.wq q * π.ind a q) • v q)

lemma conditional_inner (v : Q → H) (a : π.Label) (w : H) :
    ⟪conditional G π v a,w⟫ = π.mean G.κ (fun q => ⟪v q,w⟫) a := by
  unfold conditional Partition.mean
  change _ = (∑ q, G.wq q * (π.ind a q * ⟪v q,w⟫)) / _
  simp only [real_inner_smul_left,sum_inner,div_eq_inv_mul,mul_assoc]

lemma conditional_zero (v : Q → H) (a : π.Label) (w : H) :
    G.κ.E (fun q => π.ind a q * ⟪v q - conditional G π v a,w⟫) = 0 := by
  by_cases ha : ∃ q, π.tag q = a
  · obtain ⟨q,hq⟩ := ha
    have hp : 0 < G.κ.E (π.ind a) := by
      change 0 < ∑ s, G.wq s * π.ind a s
      refine lt_of_lt_of_le ?_ (single_le_sum (f := fun s => G.wq s * π.ind a s)
        (fun s _ => mul_nonneg (G.wq_nn s) (π.ind_nn a s)) (mem_univ q))
      simpa only [Partition.ind,hq,ite_true,mul_one,Graph.wq] using div_pos (G.dq_pos q) G.edge_pos
    simp only [inner_sub_left,conditional_inner,Partition.mean,mul_sub,Law.sub,Law.right,
      mul_div_cancel₀ _ hp.ne',sub_self]
  · push Not at ha
    simp only [Partition.ind,ha,ite_false,zero_mul,Law.const]

lemma orthogonal (v : Q → H) (w : π.Label → H) :
    G.κ.E (fun q => ⟪v q - conditional G π v (π.tag q), w (π.tag q)⟫) = 0 := by
  calc
    _ = G.κ.E (fun q => ∑ a, π.ind a q * ⟪v q - conditional G π v a, w a⟫) := by
      apply G.κ.congr
      intro q
      simp [Partition.ind,ite_mul]
    _ = ∑ a, G.κ.E (fun q => π.ind a q * ⟪v q - conditional G π v a, w a⟫) :=
      G.κ.sum univ (fun a q => π.ind a q * ⟪v q - conditional G π v a, w a⟫)
    _ = 0 := sum_eq_zero fun a _ => conditional_zero G π v a (w a)

/-- Replacing the rounded word by its class mean can only help. -/
theorem conditional_best (v : Q → H) (c : π.Label → H) :
    G.κ.E (fun q => ‖v q - conditional G π v (π.tag q)‖^2) ≤
      G.κ.E (fun q => ‖v q - c (π.tag q)‖^2) := by
  let w := fun a => conditional G π v a - c a
  have h (q : Q) : ‖v q - conditional G π v (π.tag q)‖^2 +
      2 * ⟪v q - conditional G π v (π.tag q), w (π.tag q)⟫ ≤ ‖v q - c (π.tag q)‖^2 := by
    rw [show v q - c (π.tag q) =
      v q - conditional G π v (π.tag q) + w (π.tag q) by unfold w; abel,norm_add_sq_real]
    exact le_add_of_nonneg_right (sq_nonneg _)
  simpa only [Law.add,Law.scale,orthogonal, mul_zero,add_zero] using G.κ.mono h

end RichCircles.Quant.Vector
end
