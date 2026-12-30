module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-! The logarithmic factor of the sweep decomposition. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant

def planeLog (n : ℕ) : ℝ := Real.log (10*(81*(1+(n : ℝ))^6+1)) + 1

lemma planeLog_one_le (n : ℕ) : 1 ≤ planeLog n := by
  unfold planeLog
  apply le_add_of_nonneg_left
  apply Real.log_nonneg
  have h : 0 ≤ (1 + (n : ℝ)) ^ 6 := by positivity
  linarith

end RichCircles.Quant
end
