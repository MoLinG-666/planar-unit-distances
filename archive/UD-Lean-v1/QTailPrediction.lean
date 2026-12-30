module
public import QTailJoint
public import EndCancel
public import EndMass

/-! Prediction and potential on the two tails. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Tail
open Cuts Walk Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge MeasureTheory Disc QWin Finset
open Paths ActualGrid
open scoped Classical
set_option maxHeartbeats 900000
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
  (m : Reduction.Model G) (π : Partition Q) (v : Index m.K)
set_option linter.unusedSectionVars false

def W (x : P ⊕ Q) (s : ℝ) := (major m π v s).E (miss G x)
def Jt (e : P × Q) (s : ℝ) := (major m π v s).E (both G e)
def sign (s : ℝ) : ℝ := if s < median m π v then -1 else 1
def signedW (x : P ⊕ Q) (s : ℝ) := sign m π v s * W m π v x s
def raw (x : P ⊕ Q) := ∫ s in out m π v, signedW m π v x s
def U (x : P) (v : Index m.K) := -raw m π v (.inl x)
def aboveMed := ∫ s in fullWindow m.layout π v, bit (s < median m π v)
def V (q : Q) (v : Index m.K) := -raw m π v (.inr q) - median m π v + aboveMed m π v

lemma W0 (x : P ⊕ Q) (s : ℝ) : 0 ≤ W m π v x s := Mass.nn _ fun _ => bit_nn _
lemma Wint (h : High G) (x : P ⊕ Q) : Integrable (W m π v x) := integr m π v h (miss_ok _)
lemma Jint (h : High G) (e : P × Q) : Integrable (Jt m π v e) := integr m π v h (both_ok _)
lemma s_abs (x : P ⊕ Q) (s : ℝ) : |signedW m π v x s| = W m π v x s := by
  rw [signedW,abs_mul,abs_of_nonneg (W0 _ _ _ _ _)]
  unfold sign; split <;> simp

lemma Sint (h : High G) (x : P ⊕ Q) : Integrable (signedW m π v x) := by
  have ms : Measurable (sign m π v) :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const
  apply (Wint m π v h x).mono' (ms.mul (meas m π v _)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun s => (Real.norm_eq_abs _).trans_le (s_abs m π v x s).le

lemma potential (h : High G) (x : P) :
    (weights m.primes).E (fun u => |U m π x u|) ≤ X G (allM m π) x := by
  rw [X,pool_E m π h _ (miss_ok _)]
  apply Mass.mono
  intro u
  rw [U,abs_neg,raw]
  refine abs_integral_le_integral_abs.trans ?_
  simp_rw [s_abs]
  exact le_rfl

lemma perEdge (e : P × Q) (s : ℝ) :
    |dev m π v e s - (W m π v (.inl e.1) s + W m π v (.inr e.2) s)| ≤
      2*Jt m π v e s + badAt m π v e s := by
  let d := dev m π v e s
  let M := major m π v s
  have h (i : Lab P Q) : |d - (miss G (.inl e.1) i+miss G (.inr e.2) i)| ≤
      2*both G e i+|dis e i-d| := by
    have k : dis e i ≤ miss G (.inl e.1) i + miss G (.inr e.2) i ∧
        miss G (.inl e.1) i + miss G (.inr e.2) i ≤ dis e i + 2*both G e i :=
      Finish.basic (dom G i) _ _
    have z : 0 ≤ both G e i := bit_nn _
    rw [abs_le]; constructor <;>
      linarith only [k.1,k.2,z,le_abs_self (dis e i-d),neg_le_abs (dis e i-d)]
  have k := Finish.SiteData.avgAbs M h
  simp only [Mass.sub,Mass.add,Mass.mul,Mass.const,show M.total = 1 from major_total m π v s,mul_one] at k
  exact k.trans (add_le_add_right (dif_le m π v s e) _)

lemma gap_integral {f g j c : ℝ → ℝ} {A : Set ℝ}
    (hf : Integrable f) (hg : Integrable g) (hj : Integrable j) (hc : Integrable c)
    (h : ∀ s, |f s-g s| ≤ 2*j s + c s) :
    |(∫ s in A, f s)-(∫ s in A, g s)| ≤ 2*(∫ s in A, j s)+(∫ s in A, c s) := by
  rw [←integral_sub hf.integrableOn hg.integrableOn,←integral_const_mul,
    ←integral_add (hj.const_mul _).integrableOn hc.integrableOn]
  exact abs_integral_le_integral_abs.trans (integral_mono (hf.sub hg).abs.integrableOn
    ((hj.const_mul _).add hc).integrableOn h)

lemma signed_gap (h : High G) {x : P} {q : Q} (hx : G.edge x q) :
    |(∫ s in out m π v, delta (ord m π v (x,q)) (median m π v) s) -
      (raw m π v (.inl x)+raw m π v (.inr q))| ≤
      2*(∫ s in out m π v, Jt m π v (x,q) s)+(∫ s in out m π v, badAt m π v (x,q) s) := by
  rw [raw,raw,←integral_add (Sint m π v h _).integrableOn (Sint m π v h _).integrableOn]
  refine gap_integral (stepIntegral _ _).1 ((Sint m π v h _).add (Sint m π v h _))
    (Jint m π v h _) (bad_int m π v hx) ?_
  intro s
  have e : delta (ord m π v (x,q)) (median m π v) s = sign m π v s * dev m π v (x,q) s := by
    unfold sign dev delta
    split
    next t => rw [bit_of t,abs_of_nonpos (sub_nonpos.mpr (bit_le _))]; ring
    next t => rw [bit_not t,sub_zero,abs_of_nonneg (bit_nn _),one_mul]
  rw [e,signedW,signedW,←mul_add,←mul_sub,abs_mul,
    show |sign m π v s| = 1 by unfold sign; split <;> simp,one_mul]
  exact perEdge m π v _ _

