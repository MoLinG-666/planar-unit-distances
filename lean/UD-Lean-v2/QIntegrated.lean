module
public import QTailHeight
public import QBudgetFinal
public import QRestore

/-! Three fixed vector tests and the integrated path and score estimates.
Only the two degree bounds and the graph's maximality are used here.
The growth estimate is proved before invoking the restoration argument. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Tail
open Cuts Walk Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge MeasureTheory Disc QWin Finset
open Paths ActualGrid
open scoped Classical
set_option maxHeartbeats 2000000
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
  (m : Reduction.Model G) (π : Partition Q) (v : Index m.K)
set_option linter.unusedSectionVars false

def w (p : P) := Tests.reduced (bdM m (Partition.start Q)) (dom G) (.inl p)
def g (q : Q) := Tests.reduced (bdM m (Partition.start Q)) (dom G) (.inr q)

lemma wsq (p : P) :
    ‖w m p‖^2 = 2 * X G (bdM m (Partition.start Q)) p :=
  Tests.reduced_sq _ _ _

lemma gsq (q : Q) :
    ‖g m q‖^2 = 2 * Y G (bdM m (Partition.start Q)) q :=
  Tests.reduced_sq _ _ _

lemma wsize (h : High G) : Vector.energy G (w m) ≤ 16*(m.S+1) := by
  have n := G.κ.nonneg (Y0 (G:=G) (bdM m (Partition.start Q)))
  unfold Vector.energy
  simp only [wsq,Law.scale]
  linarith only [xy_bd m (Partition.start Q) h,n]

lemma gsize (h : High G) : G.κ.E (fun q => ‖g m q‖^2) ≤ 16*(m.S+1) := by
  have n := G.μ.nonneg (X0 (G:=G) (bdM m (Partition.start Q)))
  simp only [gsq,Law.scale]
  linarith only [xy_bd m (Partition.start Q) h,n]

lemma wmax (h : High G) (p : P) : ‖w m p‖^2 ≤ 2*(m.S+1)/sigma := by
  rw [wsq,X,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have a : (bdM m (Partition.start Q)).E (miss G (.inl p)) ≤ (bdM m (Partition.start Q)).total :=
    Mass.mono _ (fun _ => bit_le _)
  exact a.trans ((bd_size m _ h).trans (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) sigma_pos.le))

def path_estimates (h : High G)
    (hp : (π.size : ℝ)/G.dP ≤ 1/10^90)
    (err : Vector.TestErrors G π ((m.S+1)/tau) (m.S+1) (Tests.u m) (Tests.v m) (w m)) :
    PathEstimates m π (Vector.cross G π (Tests.u m) (Tests.f m)) (Vector.cross G π (w m) (g m)) := by
  have he := le_trans (by norm_num : (0:ℝ) ≤ 7.5/10^10) (Disc.central_energy m.layout π).le
  have budget := Vector.path_budget_of_tests G π err (Tests.labels m h (gsize m h))
    (nonnegative_scale m) he (Paths.Δ_nonneg m π) (τ_nonneg m π) (Budget.eB0 m π)
    (Paths.T_nonneg m π) (Paths.T_le m π) (Moment.actual_kernel 100).2.1.le
    (failures_tail m.layout π) (J_far m π h) h.deg hp (Budget.energy m π h) (Budget.signed m π h)
  have big := Disc.scale_growth m.layout π budget
  exact {
    Δ := Paths.Δ m π
    cF := G.inc.E (C G (farM m π))
    cR := G.inc.E (C G (allM m π))
    eB := Budget.eB m π
    T := Paths.T m π
    X := X G (allM m π)
    Y := Y G (allM m π)
    U := U m π
    V := V m π
    posΔ := Paths.Δ_nonneg m π
    posB := Budget.eB0 m π
    posI := τ_nonneg m π
    posT := Paths.T_nonneg m π
    sizeT := Paths.T_le m π
    far := J_far m π h
    energy := Budget.energy m π h
    signed := Budget.signed m π h
    n1 := Neg.n1 m π
    n2 := Neg.n2 m π
    recovery := Neg.recovery m π
    joint := J_all m π h
    restored := Restore.restored m π _ _ _ (data m π h) big
      (one_div_le_one_div_of_le (by norm_num) h.deg) hp
    predicted := predicted m π h
    potential := potential m π h
    edge := edge_bound m π h
  }

def labels (h : High G) (k : ℝ) : LabelTests m k where
  H := Tests.Space P Q
  B := Tests.Vec P Q
  u := Tests.u m
  v := Tests.v m
  w := w m
  f := Tests.f m
  g := g m
  sizes := Tests.sizes m h (wsize m h) (wmax m h)
  labels := Tests.labels m h (gsize m h)
  estimates π _ hp err := ⟨path_estimates m π h hp err⟩

end RichCircles.Quant.Tail
end
