module
public import QTestsMasks

/-! The two central tests for the common walk partition.
The vectors use the incidence graph and its coordinates only. The path
identity therefore applies to the partition returned by the vector theorem. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Tests
open Walk Cuts Cuts.Arithmetic Cuts.GridPatterns RichCircles.Quant.Vector
open scoped Classical RealInnerProductSpace
set_option maxHeartbeats 1100000
variable {P Q : Type} [Fintype P] [Fintype Q]

abbrev Space (P Q : Type) [Fintype P] [Fintype Q] := WithLp 2 (Vec P Q × Vec P Q)
def join (a b : Vec P Q) : Space P Q := WithLp.toLp 2 (a,b)

lemma join_sq (a b : Vec P Q) : ‖join a b‖^2 = ‖a‖^2 + ‖b‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]; rfl

lemma join_inner (a b c d : Vec P Q) : ⟪join a b,join c d⟫ = ⟪a,c⟫ + ⟪b,d⟫ := rfl

lemma join_add (a b c d : Vec P Q) : join a b + join c d = join (a+c) (b+d) := rfl
lemma join_sub (a b c d : Vec P Q) : join a b - join c d = join (a-c) (b-d) := rfl

variable [Nonempty P] {G : Graph P Q} (m : Reduction.Model G)

def full (y : P ⊕ Q) := join (basis (samples m true) y) (basis (samples m false) y)
def u (p : P) := full m (.inl p)
def v (p : P) := join 0 (picked m true (.inl p))
def f (q : Q) := full m (.inr q)

lemma full_bound (y : P ⊕ Q) : ‖full m y‖^2 ≤ 2*((m.S+1)/tau) := by
  rw [full,join_sq,basis_sq,basis_sq,two_mul]
  exact add_le_add (samples_size m true) (samples_size m false)

lemma unmarked_inner (p : P) (q : Q) :
    ⟪u m p - v m p,join 0 (picked m false (.inr q))⟫ =
    ⟪picked m false (.inl p),picked m false (.inr q)⟫ := by
  rw [u,v,full,join_sub,join_inner,inner_zero_right,zero_add,←picked_add,add_sub_cancel_left]

variable {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]

omit [InnerProductSpace ℝ B] in
theorem sizes (h : Tail.High G) {w : P → B}
    (hw : energy G w ≤ 16*(m.S+1)) (hwmax : ∀ p, ‖w p‖^2 ≤ 2*(m.S+1)/sigma) :
    TestSizes G ((m.S+1)/tau) (m.S+1) (u m) (v m) w := by
  have hr := add_pos_of_nonneg_of_pos (S_nn m) zero_lt_one
  refine ⟨div_pos hr tau_pos,hr,G.μ.le (fun p => full_bound m (.inl p)),?_,hw,
    fun p => full_bound m (.inl p),?_,hwmax⟩
  · simp only [energy,v,join_sq,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
    exact (picked_avg m h).1
  · intro p
    simp only [v,join_sq,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
    exact picked_max m true _

def labels (h : Tail.High G) {g : Q → B}
    (hg : G.κ.E (fun q => ‖g q‖^2) ≤ 16*(m.S+1)) :
    CrossTests G (m.S+1) (u m) (v m) (f m) g where
  dom := join (base (samples m true) (QWin.dom G)) 0
  majority q := join (reduced (samples m true) (QWin.dom G) (.inr q)) 0
  marked q := join 0 (picked m true (.inr q))
  unmarked q := join 0 (picked m false (.inr q))
  split q := by
    simp only [f,full,join_sub,join_add,add_zero,zero_add,sub_zero,picked_add,reduced]
  miss p q he := (unmarked_inner m p q).trans (picked_zero m p q he)
  nonneg p q := (picked_nn m p q).trans_eq (unmarked_inner m p q).symm
  majority_sq := by
    simp only [join_sq,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
    exact reduced_avg m h
  marked_sq := by
    simp only [join_sq,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
    exact (picked_avg m h).2
  unmarked_sq := by
    simp only [join_sq,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
    exact G.κ.le (fun q => picked_max m false (.inr q))
  tail_sq := hg

theorem identity (π : Partition Q) :
    2 * ActualGrid.total m.layout π (fun t _ => score G π t.1 + score G π t.2) =
    Disc.centralEnergy m.layout π + 2*cross G π (u m) (f m) := by
  have h (b : Bool) :=
    basis_cross G π (samples m b)
  simp only [cross_as_cov,Mass.sub,Mass.mul] at h
  rw [←samples_score,←samples_gap,cross_as_cov]
  simp only [u,f,full,join_inner,cov_add,h]
  ring

end RichCircles.Quant.Tests
end
