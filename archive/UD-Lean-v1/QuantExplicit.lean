module
public import QuantTransfer
public import QuantNumBase

/-! Exact constants in the statement of Appendix A. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant
open scoped Classical

def expo : ℝ := 151/50
def rangeStar : ℝ := 1/(6*tStar^3)
def coeffStar : ℝ := 4*tStar^210
def powerStar : ℝ := 1/(1728*10^146)

lemma range_pos : 0 < rangeStar := by norm_num [rangeStar,tStar]
lemma range_limit : rangeStar < 1 / expo := by norm_num [rangeStar,tStar,expo]

theorem exact_gain :
    saving expo rangeStar = powerStar ∧ powerStar = 1/(1.728*10^149) ∧
      powerStar = (4/3)*(rangeStar/600) ∧ 0 < powerStar := by
  norm_num [saving,expo,rangeStar,tStar,powerStar]

/-- The paper's choice, using the stated range rather than weakening it. -/
theorem explicit_choice {n : ℝ} (hn : 1 ≤ n) (h : 2 ≤ n^(rangeStar/3)) :
    Choice n expo rangeStar rangeStar (richness n rangeStar)
      (degree n expo (richness n rangeStar)) :=
  paper_threshold hn (by norm_num [expo]) (by norm_num [expo]) range_pos range_limit h

/-- No assumption on any decomposition or on the unit graph. The only
premise of this implication is the precise Appendix A incidence theorem. -/
theorem unit_of_appendix (h : FiniteBound expo rangeStar coeffStar) :
    UnitBound (1/(1.728*10^149)) := by
  rw [← exact_gain.2.1, ← exact_gain.1]
  exact transfer (by unfold coeffStar tStar; positivity) range_pos
    (by norm_num [expo]) (by norm_num [expo]) range_limit h

/-- Regardless of the size of the unspecified range in the abstract
rich-circle theorem, the saving obtained is positive. -/
theorem power_of_general (h : RichCircleBound) :
    ∃ c : ℝ, 0 < c ∧ c < 1/3 ∧ UnitBound c := by
  obtain ⟨C,d,hC,hd,b⟩ := h 4 (by norm_num)
  let δ := min d (1/8)
  have hp : 0 < δ := lt_min hd (by norm_num)
  have hl : δ < 1/4 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨saving 4 δ, by unfold saving; linarith, by unfold saving; linarith,
    transfer hC.le hp (by norm_num) (by norm_num) hl ?_⟩
  intro P Q k hk hs hr
  apply b P Q k hk _ hr
  by_cases hz : P.card = 0
  · simpa [hz, Real.zero_rpow hp.ne', Real.zero_rpow hd.ne'] using hs
  have p1 : 1 ≤ (P.card : ℝ) := by exact_mod_cast (show 1 ≤ P.card by omega)
  exact hs.trans (Real.rpow_le_rpow_of_exponent_le p1 (min_le_left _ _))

end RichCircles.Quant
end
