module
public import QuantNumBudget
public import QuantNumGrid
public import QuantNumDisk

@[expose] public section
noncomputable section
namespace RichCircles.Quant
set_option maxHeartbeats 800000

/-! ## A.7–A.8. Converting discrepancy to a bound on the tail mass. -/

/-- Negative-score weighting at a centre or a group. -/
lemma minority_weights {b a d NA NB : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hA : b*(1-2*b)-2*(1-b)*a-2*b*d ≤ NA)
    (hB : NB ≤ b*(1-b)+2*(1-b)*d) :
    NA+NB ≤ (2-b)*NA+2*b*NB+2*(a+d) ∧
    b*(2-b)^2+(1-b)*(2*b)^2 ≤ 4*b := by
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 1-b by linarith)
    have h2 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 1-2*b by linarith)
    have h3 : (1-b)^2 ≤ 1 := by nlinarith
    linarith only [h1,h2,mul_le_mul_of_nonneg_right h3 (add_nonneg ha hd)]
  · linarith only [pow_nonneg hb 3]

/-- The two possible agreement indicators and the two edge bits.
If the edges share the required label, the signed difference is exact.
On any failure its absolute discrepancy is at most two. -/
lemma recovery_bits {Y Y' r c : ℝ}
    (hy : Y = 0 ∨ Y = 1) (hy' : Y' = 0 ∨ Y' = 1)
    (hr : r = 0 ∨ r = 1) (hc : c = 0 ∨ c = 1) :
    |(1-2*Y)*(r+c-1) - (r+1-c-2*Y')| ≤ 2 ∧
    ((Y ≠ Y' → r=0 ∧ c=0) → (Y=0 → Y'=0 → c=1) → (Y=1 → Y'=1 → r=1) →
      (1-2*Y)*(r+c-1) = r+1-c-2*Y') := by
  rcases hy with rfl|rfl <;> rcases hy' with rfl|rfl <;>
    rcases hr with rfl|rfl <;> rcases hc with rfl|rfl <;> norm_num

lemma negative_score {S E : ℝ} (hs : 50000 < S) (he : E ≤ (7.6/10^10)*(S/50000)) :
    Real.sqrt (8*S*E) + 2*0.71+2*2.2 < 6*(S/50000) := by
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ 8*S by linarith)
  have hv : Real.sqrt (8*S*E) ≤ 0.02*(S/50000) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    linarith only [h,sq_nonneg S]
  linarith

/-- The intermediate *integral* estimates, kept distinct from the
numerical estimates. 'Z' and 'iota' are integrated over the windows. -/
structure ScoreInputs (S SR cR D1 N1 N2 E Δ L I : ℝ) where
  Z : ℝ
  iota : ℝ
  abs1 : ℝ
  variation : ℝ
  n1 : N1 ≤ Real.sqrt (8*S*E) + 2*0.71 + 2*2.2
  n2 : N2 ≤ Real.sqrt (8*S*E) + 2*0.71 + 2*2.2
  absScore : abs1 ≤ L + N2 + 2*N1
  integratedRecovery : variation ≤ Δ + (2.2 + 2*4.4) + abs1
  oscillation : D1 ≤ 2*variation
  failures : iota ≤ 2.2
  doubleAgreement : Z ≤ D1 + abs1 + 2*iota
  grid : S - SR ≤ 64*Z + 49*(D1+iota)
  joint : cR ≤ 1.3*tau^gamma*(S+I)+16*I

/-- Numerical conclusions used in the rotation argument on pages 39–40. -/
structure Conclusion (S SR cR D1 neg1 neg2 : ℝ) : Prop where
  growth : 50000 < S
  most : 0.82*S < SR
  overlap : cR < 4.9*(S/50000)
  turns : D1 < 63*(S/50000)
  negative : neg1 ≤ 6*(S/50000) ∧ neg2 ≤ 6*(S/50000)

/-- From the two integrated inequalities, the lower bound on discrepancy,
and the individual score estimates, perform all numerical substitutions. -/
theorem numerical_conclusion {S SR cR D1 neg1 neg2 E Δ L I : ℝ}
    (p : PathBudget S E Δ L I)
    (gap : 7.5/10^10 < E)
    (q : ScoreInputs S SR cR D1 neg1 neg2 E Δ L I) :
    Conclusion S SR cR D1 neg1 neg2 := by
  have hs := p.growth gap
  obtain ⟨e,l⟩ := p.scaled hs
  have hn := negative_score hs (show E ≤ (7.6/10^10)*(S/50000) by linarith only [e,p.posΔ])
  have h1 := q.n1.trans hn.le
  have h2 := q.n2.trans hn.le
  have ha : q.abs1 < 20*(S/50000) := by
    linarith only [hs,q.absScore,l,h1,h2]
  have hd : D1 < 63*(S/50000) := by
    linarith only [q.integratedRecovery,q.oscillation,ha,p.posE,e,hs]
  refine ⟨hs,?_,cR_bound hs p.posI p.tail q.joint, hd,h1,h2⟩
  linarith only [q.grid,q.doubleAgreement,q.failures,hs,hd,ha]

end RichCircles.Quant
end
