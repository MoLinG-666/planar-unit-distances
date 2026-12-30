module
public import QTestsCov

/-! Weighted indicators realize a finite measure on grid partitions in a
Euclidean space, with subtraction of a common reference label allowed. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Tests
open Walk Cuts Cuts.Arithmetic Cuts.GridPatterns Finset RichCircles.Quant.Vector
open scoped Classical RealInnerProductSpace
set_option maxHeartbeats 1000000
variable {P Q : Type} [Fintype P] [Fintype Q]

abbrev Vec (P Q : Type) [Fintype P] [Fintype Q] :=
  EuclideanSpace ℝ (PartitionBits (P ⊕ Q) × ((P ⊕ Q) → Bool))

variable (Ω : Mass (PartitionBits (P ⊕ Q)))

def entry (l : PartitionBits (P ⊕ Q) → (P ⊕ Q) → Bool)
    (a : PartitionBits (P ⊕ Q) → ℝ) : Vec P Q :=
  WithLp.toLp 2 fun ij =>
    if ij.1 ∈ Ω.set then Real.sqrt (Ω.w ij.1) * (a ij.1 * bit (l ij.1 = ij.2)) else 0

lemma entry_inner (l k : PartitionBits (P ⊕ Q) → (P ⊕ Q) → Bool)
    (a b : PartitionBits (P ⊕ Q) → ℝ) :
    ⟪entry Ω l a,entry Ω k b⟫ = Ω.E (fun i => a i * b i * bit (l i = k i)) := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type,Mass.E]
  simp only [entry,PiLp.toLp_apply, RCLike.inner_apply, conj_trivial]
  symm
  refine Eq.trans ?_ (sum_subset (subset_univ Ω.set) ?_)
  · apply sum_congr rfl
    intro i hi
    rw [sum_eq_single_of_mem (l i) (mem_univ _)]
    · rw [ite_eq_left hi,ite_eq_left hi,bit_of rfl,show (k i = l i) = (l i = k i) from propext eq_comm]
      linear_combination -(a i * b i * bit (l i = k i)) * Real.sq_sqrt (Ω.pos i)
    · intro j _ hj
      simp only [ite_eq_left hi,bit_not (Ne.symm hj),mul_zero]
  · intro i _ hi
    simp [hi]

def base (dom : PartitionBits (P ⊕ Q) → (P ⊕ Q) → Bool) := entry Ω dom (fun _ => 1)
def basis (y : P ⊕ Q) := base Ω (fun i => i y)
def reduced (dom : PartitionBits (P ⊕ Q) → (P ⊕ Q) → Bool) (y : P ⊕ Q) :=
  basis Ω y - base Ω dom

lemma base_inner (l k : PartitionBits (P ⊕ Q) → (P ⊕ Q) → Bool) :
    ⟪base Ω l,base Ω k⟫ = Ω.E (fun i => bit (l i = k i)) := by
  simp only [base,entry_inner,one_mul]

lemma base_sq (dom : PartitionBits (P ⊕ Q) → (P ⊕ Q) → Bool) :
    ‖base Ω dom‖^2 = Ω.total := by
  rw [←real_inner_self_eq_norm_sq,base_inner]
  exact Ω.cong fun _ => bit_of rfl

lemma basis_sq (y : P ⊕ Q) : ‖basis Ω y‖^2 = Ω.total :=
  base_sq _ _

lemma reduced_sq (dom : PartitionBits (P ⊕ Q) → (P ⊕ Q) → Bool) (y : P ⊕ Q) :
    ‖reduced Ω dom y‖^2 = 2 * Ω.E (fun i => bit (i y ≠ dom i)) := by
  rw [reduced,norm_sub_sq_real,basis_sq,base_sq,basis,base_inner,Mass.total,
    ←Mass.mul,←Mass.sub,←Mass.add,←Mass.mul]
  apply Ω.cong
  intro i
  by_cases h : i y = dom i <;> simp [bit,h] <;> norm_num

variable [Nonempty P] (G : Graph P Q) (π : Partition Q)
variable (Ω : Mass (PartitionBits (P ⊕ Q)))

lemma basis_cross :
    cross G π (fun p => basis Ω (.inl p)) (fun q => basis Ω (.inr q)) =
      Ω.E (fun i => score G π i - 1/2*gap G π i) := by
  simp only [cross_as_cov,basis,base_inner]
  rw [cov_mass G π Ω (fun i p q => bit (i (.inl p) = i (.inr q)))]
  exact Ω.cong fun i => cov_bit G π i

lemma reduced_cross (dom : PartitionBits (P ⊕ Q) → (P ⊕ Q) → Bool) :
    cross G π (fun p => reduced Ω dom (.inl p)) (fun q => reduced Ω dom (.inr q)) =
      Ω.E (fun i => score G π i - 1/2*gap G π i) := by
  simp only [cross_as_cov,reduced,inner_sub_left,inner_sub_right,basis,base_inner,←Mass.sub]
  rw [cov_mass G π Ω (fun i p q => (bit (i (.inl p) = i (.inr q)) - bit (dom i = i (.inr q))) -
      (bit (i (.inl p) = dom i) - bit True))]
  apply Ω.cong
  intro i
  simp only [cov_sub,cov_row,cov_bit]
  rw [cov_col _ _ (fun q => bit (dom i = i (.inr q))) (fun q => by
    rw [abs_of_nonneg (bit_nn _)]; exact bit_le _)]
  ring

end RichCircles.Quant.Tests
end
