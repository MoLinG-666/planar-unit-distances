module
public import QTailBounds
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

lemma joint_bound (h : High G) (A : Index m.K → Set ℝ)
    (ha : ∀ u, MeasurableSet (A u)) (hs : ∀ u, A u ⊆ out m π u)
    {θ : ℝ} (ht : sigma ≤ θ) (hu : θ ≤ tau) (hf : ∀ u, ∀ s ∈ A u, m.f u s ≤ θ) :
    G.inc.E (C G (pool m π A)) ≤ 1.3*θ^gamma*(m.S+τerr m π)+16*τerr m π := by
  rw [Cmean,pool_E m π h _ j_ok]
  have ie : τerr m π = (weights m.primes).E (fun u => ∫ s in out m π u, noise m π u s) := rfl
  rw [ie,Reduction.Model.S,←Mass.add,←Mass.mul,←Mass.mul,←Mass.add]
  apply Mass.mono
  intro u
  have hi := (m.integrals u).1
  have hj := noise_int m π u
  have t := setIntegral_mono_on (integr m π u h j_ok).integrableOn
    ((((hi.add hj).const_mul (1.3*θ^gamma)).add (hj.const_mul 16)).integrableOn)
    (ha u) fun s h' => joint_avg m π u h ht hu (hf u s h')
  erw [integral_add ((hi.add hj).const_mul (1.3*θ^gamma)).integrableOn
    (hj.const_mul 16).integrableOn,integral_const_mul,integral_const_mul] at t
  simp only [Pi.add_apply,integral_add hi.integrableOn hj.integrableOn] at t
  have a := setIntegral_le_integral (s:=A u) hi (Filter.Eventually.of_forall (f0 m u))
  have b : (∫ s in A u, noise m π u s) ≤ ∫ s in out m π u, noise m π u s :=
    setIntegral_mono_set hj.integrableOn (Filter.Eventually.of_forall (noise0 m π u))
      (Filter.Eventually.of_forall (hs u))
  have hp := sigma_pos.trans_le ht
  refine t.trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add a b) (by positivity))
    (mul_le_mul_of_nonneg_left b (by norm_num))

lemma J_far (h : High G) :
    G.inc.E (C G (farM m π)) ≤ 1.3*sigma^gamma*(m.S+τerr m π)+16*τerr m π :=
  joint_bound m π h _ (far_meas m π) (fun _ _ t => t.1) le_rfl sigma_le_tau
    fun u s t => le_of_lt (show m.f u s < sigma from t.2)

lemma J_all (h : High G) :
    G.inc.E (C G (allM m π)) ≤ 1.3*tau^gamma*(m.S+τerr m π)+16*τerr m π := by
  refine joint_bound m π h _ (out_meas m π) (fun _ => Set.Subset.rfl) sigma_le_tau le_rfl ?_
  intro u s t
  rw [out,Paths.window] at t
  refine (show m.f u s = minority ((m.layout.sampler π).ord u) s from (m.layout.edgeMinority π u s).symm).trans_le ?_
  exact le_of_lt ((core m π u).outside (h:=arch 100 u) (by cases u <;> norm_num [arch]) t)

variable (Ω : Mass (Lab P Q))

lemma linearP (x y : P) (q : Q) :
    2*Y G Ω q ≤ X G Ω x + X G Ω y + 2*C G Ω (x,q) + 2*C G Ω (y,q) +
      2*Ω.E (testScore (.inl x) (.inr q) (.inl y)) := by
  unfold X Y C
  simp only [←Mass.mul,←Mass.add]
  exact Ω.mono fun i => Finish.local1 _ _ _ _

lemma linearQ (x : P) (q r : Q) :
    2*X G Ω x ≤ Y G Ω q + Y G Ω r + 2*C G Ω (x,q) + 2*C G Ω (x,r) +
      2*Ω.E (testScore (.inr q) (.inl x) (.inr r)) := by
  unfold X Y C
  simp only [←Mass.mul,←Mass.add]
  apply Ω.mono
  intro i
  have e (a b : P ⊕ Q) : Finish.co (dom G i) (i a) (i b) = Finish.co (dom G i) (i b) (i a) := by
    unfold Finish.co; rw [and_comm]
  unfold both
  dsimp only
  rw [e (.inl x) (.inr q),e (.inl x) (.inr r)]
  exact Finish.local1 _ _ _ _

lemma far_score (h : High G) (x q y : P ⊕ Q) :
    (farM m π).E (testScore x q y) = tails m π x q y - (bdM m π).E (testScore x q y) := by
  rw [←tail_eq m π h,pool_split m π h,add_sub_cancel_right]

end RichCircles.Quant.Tail
end
