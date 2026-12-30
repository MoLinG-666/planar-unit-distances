module
public import QTailMeasure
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

lemma τ_nonneg : 0 ≤ τerr m π :=
  Mass.nn _ fun u => integral_nonneg (noise0 m π u)

lemma bd_size (h : High G) : (bdM m π).total ≤ m.S / sigma := by
  let F := fun i : Lab P Q => bit (ell G i ≠ 0)
  have hf : Valid G F := fun _ he => bit_not (not_not.mpr he)
  have ht : (bdM m π).total = (bdM m π).E F := by
    unfold Mass.total Mass.E
    apply sum_congr rfl
    intro i _
    by_cases hz : ell G i = 0
    · have e : (bdM m π).w i = 0 := by
        unfold bdM pool wt atom
        simp [bit,hz,Mass.const]
      rw [e,zero_mul,zero_mul]
    · rw [show F i = 1 from bit_of hz]
  rw [ht,pool_E m π h _ hf,le_div_iff₀ sigma_pos,mul_comm,←Mass.mul]
  apply Mass.mono
  intro u
  rw [←integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := bd m π u) (m.integrals u).1
    (Filter.Eventually.of_forall (f0 m u)))
  refine setIntegral_mono_on ((integr m π u h hf).const_mul _).integrableOn
    (m.integrals u).1.integrableOn (bd_meas m π u) ?_
  intro s hs
  have t := (major m π u s).mono (f:=F) (g:=fun _ => 1) (fun _ => bit_le _)
  rw [Mass.const,major_total,one_mul] at t
  exact (mul_le_of_le_one_right sigma_pos.le t).trans hs.2

def X (G : Graph P Q) (Ω : Mass (Lab P Q)) (x : P) := Ω.E (miss G (.inl x))
def Y (G : Graph P Q) (Ω : Mass (Lab P Q)) (q : Q) := Ω.E (miss G (.inr q))
def C (G : Graph P Q) (Ω : Mass (Lab P Q)) (e : P × Q) := Ω.E (both G e)

variable (Ω : Mass (Lab P Q))
lemma X0 (x : P) : 0 ≤ X G Ω x := Ω.nn fun _ => bit_nn _
lemma Y0 (q : Q) : 0 ≤ Y G Ω q := Ω.nn fun _ => bit_nn _
lemma C0 (e : P × Q) : 0 ≤ C G Ω e := Ω.nn fun _ => bit_nn _
lemma Cmean : G.inc.E (C G Ω) = Ω.E (J G) := (swapLaw Ω G.inc _).symm

lemma XY : G.μ.E (X G Ω) + G.κ.E (Y G Ω) = Ω.E (ell G) := by
  unfold ell
  simp only [massEq,Mass.add,swapLaw]
  rfl

lemma ell_total (h : High G) :
    (allM m π).E (ell G) ≤ 8*(m.S+τerr m π) := by
  rw [pool_E m π h _ (show Valid G (ell G) from fun _ he => he)]
  unfold Reduction.Model.S τerr tailI
  change _ ≤ 8*((weights m.primes).E _ + (weights m.primes).E _)
  rw [←Mass.add,←Mass.mul]
  apply Mass.mono
  intro u
  have hi := (m.integrals u).1
  have hj := noise_int m π u
  have t := integral_mono (μ:=volume.restrict (out m π u))
    (integr m π u h (show Valid G (ell G) from fun _ he => he)).integrableOn
    ((hi.add hj).const_mul 8).integrableOn (ell_avg m π u h)
  simp only [Pi.add_apply,integral_const_mul,integral_add hi.integrableOn hj.integrableOn] at t
  exact t.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (setIntegral_le_integral hi (Filter.Eventually.of_forall (f0 m u))) _)
    (by norm_num))

lemma xy_all (h : High G) :
    G.μ.E (X G (allM m π)) + G.κ.E (Y G (allM m π)) ≤ 8*(m.S+τerr m π) :=
  (XY _).trans_le (ell_total m π h)

lemma xy_far (h : High G) :
    G.μ.E (X G (farM m π)) + G.κ.E (Y G (farM m π)) ≤ 8*(m.S+τerr m π) := by
  rw [XY]
  have t := ell_total m π h
  rw [pool_split m π h] at t
  exact le_trans (le_add_of_nonneg_right ((bdM m π).nn ell_nn)) t

lemma xy_bd (h : High G) :
    G.μ.E (X G (bdM m π)) + G.κ.E (Y G (bdM m π)) ≤ 8*(m.S+1) := by
  rw [XY]
  have t := ell_total m π h
  rw [pool_split m π h] at t
  have n := (farM m π).nn (ell_nn (G:=G))
  have b : τerr m π ≤ 5*tau := failures_tail m.layout π
  unfold tau at b
  linarith only [t,n,b]

