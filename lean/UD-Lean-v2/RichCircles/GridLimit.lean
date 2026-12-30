module

public import RichCircles.GridBudget

/-! From the input profiles and uniform geometric data to (A).
The vertex sets, places and path sets may vary with n. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts
open Filter Topology

structure Series where
  V : ℕ → Type
  X : ℕ → Type
  a : ∀ n, System (V n) (X n)
  C : ℝ
  budget : ∀ n, Budget (a n) C
  tau : Tendsto (fun n => (a n).par.τ) atTop (𝓝 0)
  smallSets : Tendsto (fun n => (a n).par.η) atTop (𝓝 0)
  bands : ∀ M : ℝ, 0 < M → ∃ K : ℝ, ∀ᶠ n in atTop, Nonempty (Bands (a n) K M)

namespace Series
variable (s : Series)
def S (n : ℕ) := (s.a n).S
def F (n : ℕ) := (s.a n).F
def D (n : ℕ) := (s.a n).D
def err (n : ℕ) := Budget.error s.C (s.a n).par.τ (s.a n).par.η

theorem errLimit : Tendsto s.err atTop (𝓝 0) := by
  have t := s.tau
  have u := s.smallSets
  unfold err Budget.error
  simpa only [zero_mul,mul_zero,add_zero] using
    ((((t.const_mul 4).add (((u.const_mul 4).add (t.const_mul 2)).mul_const s.C)).add
      (t.const_mul (8*s.C))).add (t.const_mul (18*s.C^2))).add ((t.const_mul 6).mul_const s.C)

lemma err0 (n : ℕ) : 0 ≤ s.err n := by
  have hc : 0 ≤ s.C := by linarith [(s.budget n).C1]
  have ht := (s.a n).par.ht
  have he := (s.a n).par.he
  unfold err Budget.error
  positivity

theorem growth : Tendsto s.S atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  let M := max b 1
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨K,hK⟩ := s.bands M hm
  let L := 16 * Sample.constant K ^ 2 * (M+1)
  have t : Tendsto (fun n => L*s.err n) atTop (𝓝 0) := by
    simpa only [mul_zero] using s.errLimit.const_mul L
  filter_upwards [hK,t.eventually_lt_const zero_lt_one] with n hn h
  obtain ⟨w⟩ := hn
  by_contra! hsmall
  have hs : (s.a n).S ≤ M := hsmall.le.trans (le_max_left _ _)
  have h1 := w.force hm hs
  have h2 : (s.a n).energy ≤ 4 * (s.err n*(M+1)) :=
    (s.budget n).extreme.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add_left hs 1) (s.err0 n)) (by norm_num))
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4*Sample.constant K ^ 2 by positivity)
  unfold L at h
  linarith only [h1,h3,h]

theorem doubleLimit : Tendsto (fun n => s.D n / s.S n) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    filter_upwards [s.growth.eventually_gt_atTop 0] with n hn
    exact hl.trans_le (div_nonneg (s.a n).D0 hn.le)
  intro u hu
  let ε := u/2
  have he : 0 < ε := by unfold ε; positivity
  have hv : ε^2 < ε*u := by unfold ε; nlinarith
  have ht : Tendsto (fun n => ε*(s.a n).par.τ + ε^2 + s.err n +
      (ε*s.C+s.C+s.err n)/s.S n) atTop (𝓝 (ε^2)) := by
    have d : Tendsto (fun n => (ε*s.C+s.C+s.err n)/s.S n) atTop (𝓝 0) :=
      (tendsto_const_nhds.add s.errLimit).div_atTop s.growth
    simpa only [mul_zero,zero_add,add_zero] using
      ((((s.tau.const_mul ε).add_const (ε^2)).add s.errLimit).add d)
  filter_upwards [s.growth.eventually_gt_atTop 0,ht.eventually_lt_const hv] with n hn h
  apply (div_lt_iff₀ hn).mpr
  rw [← lt_sub_iff_add_lt'] at h
  have h' := (div_lt_iff₀ hn).mp h
  have hd : ε*s.D n ≤ (ε*(s.a n).par.τ+ε^2)*s.S n + ε*s.C + s.C +
      s.err n*(s.S n+1) := (s.budget n).double he
  apply lt_of_mul_lt_mul_left _ he.le
  linarith only [h',hd]

/-- Uniform in every sequence of cut vectors. The bound is already
simultaneous at each n, including choices made from the path law. -/
theorem uniform :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ n, ∀ t : s.V n → ℝ, (∀ v, ((s.a n).atV v).p.center (t v)) →
        (1/2)*(s.a n).weight.E (fun v => ((s.a n).atV v).gap (t v)) +
          (s.a n).weight.E (fun v => ((s.a n).atV v).p.gain (t v)) ≤
          s.C + e n*(s.S n+1) := by
  exact ⟨s.err,s.errLimit,fun n t ht => (s.budget n).uniform t ht⟩

/-- Both conclusions of (A) for a sequence of arithmetic grid profiles. -/
theorem assertionA : Tendsto s.S atTop atTop ∧
    Tendsto (fun n => s.F n / s.S n) atTop (𝓝 0) := by
  refine ⟨s.growth,RichCircles.minorityLimit s.S s.F s.D
    (fun n => 2*(s.a n).par.τ) (coeff s.C) s.C s.growth s.doubleLimit ?_ ?_⟩
  · simpa only [mul_zero] using s.tau.const_mul 2
  · exact Eventually.of_forall fun n => ⟨(s.a n).F0,(s.budget n).finalBound⟩
end Series
end RichCircles.Cuts
end
