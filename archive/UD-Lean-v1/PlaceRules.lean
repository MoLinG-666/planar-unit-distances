module
public import PlaceSampler

/-! The two kernels, their error functions and quantitative constants.
The same H can also be enlarged to cover graph constants. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open Real MeasureTheory Set
open scoped Classical

structure Scale (P : Params) : Prop where
  large : 32 ≤ P.H
  pos : 0 < P.τ
  small : P.τ ≤ 1/(4*√2)
  rate : P.δ+P.ρ ≤ P.τ^2

variable {P : Params}

lemma Scale.half (a : Scale P) : P.τ ≤ 1/2 := by
  apply a.small.trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [Real.one_lt_sqrt_two]

lemma rootBound : √2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
lemma cutoffBound : Squares.cutoff ≤ 7 := by
  unfold Squares.cutoff
  linarith only [log_le_sub_one_of_pos (by positivity : (0:ℝ) < 4*√2),rootBound]

structure Rules (τ c b : ℝ) where
  k : Kernel
  chart : Charts k
  pad : ℝ
  err : ℝ → ℝ → ℝ
  pad0 : 0 ≤ pad
  pad_le : pad ≤ b
  bound : c + 4*k.cost ≤ b
  width0 : 0 ≤ k.width
  tail0 : 0 ≤ k.tail
  shift : k.tail ≤ τ*b
  extend : τ*k.width ≤ b
  nonneg : ∀ x s, 0 ≤ err x s
  int : ∀ x, Integrable (err x)
  full : ∀ x, (∫ s, err x s) ≤ b
  tail : ∀ x L U, L+k.width ≤ x → x+k.width ≤ U →
    (∫ s, (Icc L U)ᶜ.indicator (err x) s) ≤ τ*b

def realRules (a : Scale P) : Rules P.τ (log 2) P.H where
  k := Squares.kernel (log (1/P.τ))
  chart := Squares.charts _
  pad := Squares.cutoff
  err := Squares.failure
  pad0 := Squares.cutoff0
  pad_le := by linarith only [cutoffBound,a.large]
  bound := by
    have c : (Squares.kernel (log (1/P.τ))).cost ≤ Squares.cutoff + 1/16 :=
      Squares.firstMoment
    linarith only [c,cutoffBound,a.large,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  width0 := Squares.cutoff0.trans (Squares.logPadding a.pos a.small).1
  tail0 := integral_nonneg fun _ => le_max_left _ _
  shift := by
    refine (Squares.logPadding a.pos a.small).2.trans ?_
    rw [mul_comm P.τ]
    exact mul_le_mul_of_nonneg_right (by linarith only [a.large,rootBound]) a.pos.le
  extend := (paddingBound a.pos).trans P.hH
  nonneg := Squares.failNonneg
  int := Squares.failIntegrable
  full x := (Squares.failFull x).trans (by linarith only [a.large,cutoffBound])
  tail x L U l r := by
    refine (Squares.failLogTail a.pos a.small l r).trans ?_
    rw [mul_comm P.τ]
    exact mul_le_mul_of_nonneg_right (by linarith only [a.large,rootBound]) a.pos.le

def finiteRules (τ : ℝ) : Rules τ 0 0 where
  k := flat
  chart := exactCharts
  pad := 0
  err _ _ := 0
  pad0 := le_rfl
  pad_le := le_rfl
  bound := by simp [flat]
  width0 := le_rfl
  tail0 := le_rfl
  shift := by simp [flat]
  extend := by simp [flat]
  nonneg _ _ := le_rfl
  int _ := integrable_zero _ _ _
  full _ := by simp
  tail _ _ _ _ _ := by simp

variable {K : Type*} [Field K] [NumberField K]
def rules (a : Scale P) (v : Index K) : Rules P.τ (md v).loss (arch P.H v) :=
  match v with
  | .inl _ => realRules a
  | .inr _ => finiteRules P.τ

lemma exactWidth (a : Scale P) (v : Index K) :
    (rules a v).k.width = arch (log (1/P.τ)) v := by cases v <;> rfl

lemma exactPad (a : Scale P) (v : Index K) :
    (rules a v).pad = arch Squares.cutoff v := by cases v <;> rfl

end RichCircles.Cuts.Arithmetic
end
