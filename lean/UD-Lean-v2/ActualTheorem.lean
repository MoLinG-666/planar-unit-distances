module
public import ActualViolation
public import ActualConclusion

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk Finset Filter GridPatterns
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {π : Partition Q} {p : Params}


open Topology
namespace Pick
variable {b : ℝ}
lemma stepLimit : Tendsto step atTop atTop :=
  tendsto_atTop_mono (fun n => (show (n:ℝ) ≤ step n by unfold step;linarith)) tendsto_natCast_atTop_atTop

namespace Violation
variable {Y : Input} {n : ℕ}
lemma growth (h : Violation Y b n) : step n < 2*Y.k^b := by
  have k := Y.pos
  have t := mul_le_mul_of_nonneg_right (Y.countRight h.same) (by positivity : 0 ≤ Y.k^b)
  apply lt_of_mul_lt_mul_right _ (sq_nonneg Y.N)
  linarith only [t,h.beats]
lemma many (h : Violation Y b n) : Y.many b :=
  (le_mul_of_one_le_left (sq_nonneg _) (step1 n)).trans h.beats.le
end Violation

theorem grow (hb : 2 < b) {X : ℕ → Input} (h : ∀ n, Violation (X n) b n) :
    Tendsto (fun n => (X n).k) atTop atTop := by
  apply tendsto_atTop.mpr
  intro c
  filter_upwards [stepLimit.eventually (eventually_ge_atTop (2*(max c 0)^b))] with n hn
  refine le_trans (le_max_left c 0) ((Real.rpow_le_rpow_iff (le_max_right _ _) (X n).pos.le
    (show 0 < b by linarith)).mp ?_)
  linarith only [hn,(h n).growth]

def fromViolations (hb : 2 < b) (X : ℕ → Input) (h : ∀ n, Violation (X n) b n)
    (j : ∀ n, Choice (X n) b) : Run b where
  hb := hb
  X := X
  many n := (h n).many
  grow := grow hb h
  sparse r := by
    filter_upwards [stepLimit.eventually (eventually_ge_atTop r)] with n hn
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith [(X n).rich] : 1 ≤ (X n).k) hn).trans (h n).narrow
  j := j

/-- No graph, number-field or limiting assumptions are supplied here. -/
theorem counterexamples (bad : ¬ RichCircleBound) :
    ∃ (b : ℝ) (X : ℕ → Input), 2 < b ∧ ∀ n, Violation (X n) b n := by
  unfold RichCircleBound at bad
  push Not at bad
  obtain ⟨b,hb,h⟩ := bad
  have ex (n : ℕ) : ∃ Y : Input, Violation Y b n := by
    obtain ⟨s,t,k,hk,hr,rich,large⟩ := h (step n) (1/step n) (step0 n) (one_div_pos.mpr (step0 n))
    exact original hk hr rich large
  choose X v using ex
  exact ⟨b,X,hb,v⟩

/-- The contrapositive setup of the draft implies (A) for an actual
maximizing sequence, and for every reciprocal number-field model of it. -/
theorem assertionA_of_failure (bad : ¬ RichCircleBound) :
    ∃ (b : ℝ) (r : Run b), (∀ n, Violation (r.X n) b n) ∧ (∃ M : r.Models, ∀ n, (M n).separated) ∧
      ∀ M : r.Models, Tendsto (fun n => (M n).S) atTop atTop ∧
        Tendsto (fun n => (M n).F/(M n).S) atTop (𝓝 0) := by
  obtain ⟨b,X,hb,h⟩ := counterexamples bad
  let r := fromViolations hb X h (fun n => (choose (X n) b).some)
  exact ⟨b,r,h,r.separated,r.assertionA⟩
end Pick

end RichCircles.Cuts.Arithmetic
end
