module
public import QuantNumBase

@[expose] public section
noncomputable section
namespace RichCircles.Quant
set_option maxHeartbeats 800000

/-! ## A.3–A.5. Rounding, partition error, and both estimates (36). -/

lemma rounding {η A : ℝ} (hη : η ≤ 1/10^90) (hA : 0 ≤ A) (hA' : A ≤ 3) :
    Real.sqrt ((η + 3/tStar)*A) + 1/tStar < 4/Real.sqrt tStar := by
  have m : (η + 3/tStar)*A ≤ (1/10^90+3/tStar)*3 :=
    mul_le_mul (add_le_add_left hη _) hA' hA (by unfold tStar; positivity)
  have h1 : Real.sqrt ((η + 3/tStar)*A) < 1.55/10^24 := by
    exact (Real.sqrt_lt' (by norm_num)).mpr (m.trans_lt (by norm_num [tStar]))
  have h2 : Real.sqrt tStar ≤ 2.5*10^24 := by norm_num [Real.sqrt_le_iff,tStar]
  have h3 : (1.6:ℝ)/10^24 ≤ 4/Real.sqrt tStar := by
    rw [le_div_iff₀ (by unfold tStar; positivity)]
    linarith only [h2]
  unfold tStar at *
  linarith

lemma vector_sizes :
    2+(35:ℝ)/100+16/100 < 3 ∧
    2+1/(100*tau)+2/(100*sigma) < (10:ℝ)^62 := by
  norm_num [tau,sigma]

lemma sqrt35 : Real.sqrt 35 ≤ 6 := by norm_num [Real.sqrt_le_iff]
lemma sqrt_t_star : (2:ℝ)*10^24 ≤ Real.sqrt tStar :=
  Real.le_sqrt_of_sq_le (by norm_num [tStar])
lemma sqrt_t_tau : (6.3:ℝ)*10^16 ≤ Real.sqrt (tStar*tau) :=
  Real.le_sqrt_of_sq_le (by norm_num [tStar,tau])

lemma cross_cost {S bC bB : ℝ} (hS : 0 ≤ S)
    (hc : -bC ≤ 4*(6+Real.sqrt 35+10)*(S+1)/Real.sqrt (tStar*tau))
    (hb : |bB| ≤ 160*(S+1)/Real.sqrt tStar) :
    -2*bC - 4*bB ≤ 3*tau*(S+1) ∧ -4*bB ≤ 3*tau*(S+1) := by
  have hs : 0 ≤ S+1 := by positivity
  have h1 := hc.trans (div_le_div₀ (by positivity)
    (show 4*(6+Real.sqrt 35+10)*(S+1) ≤ 4*(6+6+10)*(S+1) by
      exact mul_le_mul_of_nonneg_right (by linarith only [sqrt35]) hs)
    (by norm_num) sqrt_t_tau)
  have h2 := (neg_le_abs bB).trans (hb.trans
    (div_le_div_of_nonneg_left (by positivity) (by norm_num) sqrt_t_star))
  unfold tau
  constructor <;> linarith only [h1,h2,hS]

lemma repeat_cost {η ρ T S I : ℝ} (hη : η ≤ 1/10^90) (hρ : ρ ≤ 1/10^90)
    (hS : 0 ≤ S) (hI : 0 ≤ I) (hi : I ≤ 5*tau) (hT : 0 ≤ T)
    (ht : T ≤ S/tau+200) :
    (η+ρ)*(3*(T+S/sigma)+16*(S+I)) < (1/10^28)*(S+1) := by
  have hv := mul_le_mul_of_nonneg_right (add_le_add hη hρ)
    (show 0 ≤ 3*(T+S/sigma)+16*(S+I) by have := sigma_pos; positivity)
  unfold tau sigma at *
  linarith only [hv,hi,ht,hS]

/-- Inputs here are the two summed path inequalities before numerical
absorption and bounds on the cross terms before the substitutions. -/
structure PathBudget (S E Δ L I : ℝ) where
  beta : ℝ
  bC : ℝ
  bB : ℝ
  cF : ℝ
  eB : ℝ
  r : ℝ
  posS : 0 ≤ S
  posE : 0 ≤ E
  posΔ : 0 ≤ Δ
  posI : 0 ≤ I
  posB : 0 ≤ eB
  mean : beta ≤ 0.39
  tail : I ≤ 5*tau
  overlap : cF ≤ 1.3*sigma^gamma*(S+I)+16*I
  crossC : -bC ≤ 4*(6+Real.sqrt 35+10)*(S+1)/Real.sqrt (tStar*tau)
  crossB : |bB| ≤ 160*(S+1)/Real.sqrt tStar
  repeated : r ≤ (1/10^28)*(S+1)
  energy : E+Δ+2*eB ≤ 8*cF+50*tau+r-2*bC-4*bB
  signed : L+Δ+2*eB ≤ 4*beta+60*tau+8*cF+r-4*bB

variable {S E Δ L I : ℝ}

theorem PathBudget.absorb (p : PathBudget S E Δ L I) :
    E+Δ ≤ 4*tau*(S+1)+1/10^11 ∧
    L ≤ 4*p.beta+4*tau*(S+1)+1/10^11 := by
  obtain ⟨h1,h2⟩ := cross_cost p.posS p.crossC p.crossB
  have h3 := cF_bound p.posS p.posI p.tail p.overlap
  have h4 := p.energy
  have h5 := p.signed
  unfold tau at *
  constructor <;> linarith only [h1,h2,h3,h4,h5,p.posS,p.posΔ,p.posB,p.repeated]

theorem PathBudget.growth (p : PathBudget S E Δ L I) (hE : 3/10^10 < E) :
    50000 < S := by
  have h := p.absorb.1
  unfold tau at h
  linarith only [hE,h,p.posΔ]

theorem PathBudget.scaled (p : PathBudget S E Δ L I) (hs : 50000 < S) :
    E+Δ < (4/10^10)*(S/50000) ∧ L < 1.6*(S/50000) := by
  obtain ⟨h1,h2⟩ := p.absorb
  unfold tau at h1 h2
  constructor <;> linarith only [h1,h2,p.mean,hs]

end RichCircles.Quant
end
