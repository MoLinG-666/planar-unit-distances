module
public import QuantActualGrid
public import QuantNumMoment

/-! Failure costs over the actual field and the quantitative windows. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.ActualGrid
open Cuts Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge Walk
open Finset MeasureTheory NumberField Disc
open scoped Classical
set_option maxHeartbeats 800000

/-- Only the error functions of these rules are used here. They are independent
of the window widths in the qualitative result. -/
private def base : Params :=
  ⟨32,0,0,tau,0,by norm_num, le_rfl,le_rfl,zero_le_one,tau_pos.le,le_rfl⟩

private theorem base_scale : Scale base := by
  refine ⟨le_rfl,tau_pos,?_,by norm_num [base,tau]⟩
  change tau ≤ 1/(4*Real.sqrt 2)
  rw [le_div_iff₀ (by positivity)]
  unfold tau
  linarith only [sqrt_two_bound]

private lemma full (a : ℝ) : (∫ s, Squares.failure a s) ≤ 2.2 := by
  have hr := Squares.rowLaw a
  have hc := Squares.colLaw a
  have h := integral_mono (Squares.failIntegrable a)
    (hr.integrable.abs.add hc.integrable.abs) (Squares.failLe a)
  erw [integral_add hr.integrable.abs hc.integrable.abs,hr.absolute,hc.absolute] at h
  have t : Squares.costX < 1.1 := Moment.absolute
  linarith only [h,t]

private lemma tail_one (L R a : ℝ) :
    (∫ s in (Set.Icc (L-100) (R+100))ᶜ, Squares.failure a s) ≤
      Real.sqrt 2 / 2 * Real.exp (-100) + 2.2*(bit (a < L) + bit (R < a)) := by
  have hr := setIntegral_le_integral (s := (Set.Icc (L-100) (R+100))ᶜ)
    (Squares.failIntegrable a) (Filter.Eventually.of_forall (Squares.failNonneg a))
  have h0 : 0 ≤ Real.sqrt 2 / 2 * Real.exp (-100) := by positivity
  rcases lt_or_ge a L with h|h
  · rw [bit_of h]
    linarith only [hr,full a,h0,bit_nn (R < a)]
  rcases lt_or_ge R a with k|k
  · rw [bit_of k]
    linarith only [hr,full a,h0,bit_nn (a < L)]
  rw [bit_not (not_lt.mpr h),bit_not (not_lt.mpr k),add_zero,mul_zero,add_zero,
    ←integral_indicator measurableSet_Icc.compl]
  have ht := Squares.failTail (a := a) (h := 100) (L := L-100) (U := R+100)
    (by linarith only [cutoffBound]) (by linarith only [h]) (by linarith only [k])
  unfold Squares.tail at ht
  linarith only [ht]

variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P] [Field K] [NumberField K]
variable {G : Graph P Q} (l : Layout G K) (π : Partition Q) (v : Index K)

private lemma identify (T : Set ℝ) :
    (∫ s in T, avg l π v (I G) s) =
      ((l.sampler π).ord v).E fun a => ∫ s in T, (rules base_scale v).err a s := by
  have eq : avg l π v (I G) =ᵐ[volume] (l.sampler π).fail base_scale v := by
    filter_upwards [l.avgFailure π v base_scale] with s h
    simp only [avg,I,bit_event]
    exact h
  rw [integral_congr_ae (ae_restrict_of_ae eq)]
  unfold Sampler.fail Mass.E
  rw [integral_finsetSum _ (f := fun a s => ((l.sampler π).ord v).w a *
    (rules base_scale v).err a s)
    (fun a _ => ((rules base_scale v).int a).integrableOn.const_mul _)]
  exact sum_congr rfl fun _ _ => integral_const_mul _ _

/-- Even the complete-line failure cost is at most 2.2. -/
theorem failures_on (T : Index K → Set ℝ) :
    (weights (l.sampler π).primes).E (fun v => ∫ s in T v, avg l π v (I G) s) ≤ 2.2 := by
  refine le_trans ?_ (archAverage (l.sampler π).primes 2.2).le
  apply Mass.mono
  intro u
  rw [identify]
  apply le_trans _ (show ((l.sampler π).ord u).E (fun _ => arch 2.2 u) ≤ arch 2.2 u from by
    rw [Mass.const,Sampler.ord_one,mul_one])
  apply Mass.mono
  intro a
  cases u with
  | inl p => exact (setIntegral_le_integral (Squares.failIntegrable a)
      (Filter.Eventually.of_forall (Squares.failNonneg a))).trans (full a)
  | inr p =>
    change (∫ _ in T (.inr p), (0:ℝ)) ≤ 0
    simp

theorem failures : total l π (I G) ≤ 2.2 := failures_on l π (fullWindow l π)

def tailI := (weights (l.sampler π).primes).E fun u =>
  ∫ s in (fullWindow l π u)ᶜ, avg l π u (I G) s

theorem failures_tail : tailI l π ≤ 5*tau := by
  refine le_trans ?_ (archAverage (l.sampler π).primes (5*tau)).le
  apply Mass.mono
  intro u
  rw [identify]
  cases u with
  | inr p =>
    change (((l.sampler π).ord (.inr p)).E fun a => ∫ _ in (fullWindow l π (.inr p))ᶜ, (0:ℝ)) ≤ 0
    simp [Mass.const]
  | inl p =>
    let μ := (l.sampler π).ord (.inl p)
    let c := placeCore l π p
    have hu : μ.total = 1 := Sampler.ord_one _ _
    have hh := μ.mono (tail_one c.L c.R)
    rw [Mass.add,Mass.const,hu,mul_one,Mass.mul,Mass.add] at hh
    have hl : μ.E (fun a => bit (a < c.L)) < tau := c.lower
    have hr : μ.E (fun a => bit (c.R < a)) < tau := c.upper
    refine hh.trans ?_
    change _ ≤ 5*tau
    linarith only [hl,hr,grid_tail.1]

end RichCircles.Quant.ActualGrid
end
