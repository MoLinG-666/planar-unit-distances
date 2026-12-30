module
public import QuantCrossLaw

/-! Quantitative cross terms in the two-path estimate. The hypotheses here
separate the norms and orthogonality properties of the label vectors from
the partition and the Hilbert-space estimates. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Vector
open Walk Finset
open scoped Classical RealInnerProductSpace

variable {P Q H B : Type} [Fintype P] [Fintype Q] [Nonempty P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  (G : Graph P Q) (π : Partition Q)
  {u v : P → H} {w : P → B} {f : Q → H} {g : Q → B} {R : ℝ}

/-- The unmarked test only pairs with marked point labels on an edge. -/
structure CrossTests (R : ℝ) (u v : P → H) (f : Q → H) (g : Q → B) where
  dom : H
  majority : Q → H
  marked : Q → H
  unmarked : Q → H
  split : ∀ q, f q - dom = majority q + marked q + unmarked q
  miss : ∀ p q, G.edge p q → ⟪u p - v p,unmarked q⟫ = 0
  nonneg : ∀ p q, 0 ≤ ⟪u p - v p,unmarked q⟫
  majority_sq : G.κ.E (fun q => ‖majority q‖^2) ≤ 36*R
  marked_sq : G.κ.E (fun q => ‖marked q‖^2) ≤ 35*R
  unmarked_sq : G.κ.E (fun q => ‖unmarked q‖^2) ≤ R/tau
  tail_sq : G.κ.E (fun q => ‖g q‖^2) ≤ 16*R

theorem cross_bounds (hr : 0 < R) (e : TestErrors G π (R/tau) R u v w)
    (s : CrossTests G R u v f g) :
    -cross G π u f ≤ 4*(6 + Real.sqrt 35 + 10)*R / Real.sqrt (tStar*tau) ∧
    |cross G π w g| ≤ 160*R / Real.sqrt tStar := by
  have hτ := tau_pos
  have ht : 0 < tStar := by norm_num [tStar]
  have h1 := pairing_cs G π u s.majority (c := 24*R/Real.sqrt (tStar*tau))
    (by positivity) e.center s.majority_sq (by positivity) (by
      rw [div_pow,Real.sq_sqrt (by positivity)]
      exact le_of_eq (by field_simp; ring))
  have h2 := pairing_cs G π u s.marked (c := 4*Real.sqrt 35*R/Real.sqrt (tStar*tau))
    (by positivity) e.center s.marked_sq (by positivity) (by
      rw [div_pow,Real.sq_sqrt (by positivity),mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
      exact le_of_eq (by field_simp; ring))
  have h3 := pairing_cs G π v s.unmarked (c := 40*R/Real.sqrt (tStar*tau))
    (by positivity) e.marked s.unmarked_sq (by positivity) (by
      rw [div_pow,Real.sq_sqrt (by positivity)]
      exact le_of_eq (by field_simp; ring))
  have h4 := pairing_cs G π w g (c := 160*R/Real.sqrt tStar)
    (by positivity) e.tail s.tail_sq (by positivity) (by
      rw [div_pow,Real.sq_sqrt ht.le]
      exact le_of_eq (by field_simp; ring))
  constructor
  · refine (cross_split G π u v f s.majority s.marked s.unmarked s.dom s.split
      s.miss s.nonneg).trans ?_
    exact (add_le_add (add_le_add (abs_le.mp h1).2 (abs_le.mp h2).2)
      (abs_le.mp h3).2).trans_eq (by ring)
  · rw [← cross_eq, abs_neg] at h4
    exact h4

/-- The square identity on page 34. The average of the extra term vanishes
after conditioning at each point and label. -/
theorem square_decomposition (u : P → H) (f : Q → H) :
    G.inc.E (fun e => ‖mean G u e.2‖^2 + ‖groupMean G π e.1 f (π.tag e.2)‖^2 -
      2*⟪mean G u e.2,f e.2⟫) =
    G.inc.E (fun e => ‖mean G u e.2 - groupMean G π e.1 f (π.tag e.2)‖^2) +
      2*cross G π u f := by
  let M := mean G u
  let N := fun e : P × Q => groupMean G π e.1 f (π.tag e.2)
  let A := fun e : P × Q => groupMean G π e.1 M (π.tag e.2)
  have hz : G.inc.E (fun e => ⟪f e.2 - N e,A e⟫) = 0 := by
    refine Eq.trans (G.μ.congr (g := fun _ => 0) ?_) (G.μ.const 0)
    exact fun p => group_orthogonal G π p f (groupMean G π p M)
  have h (e : P × Q) : ‖M e.2‖^2 + ‖N e‖^2 - 2*⟪M e.2,f e.2⟫ =
      ‖M e.2 - N e‖^2 + 2*⟪M e.2 - A e,N e - f e.2⟫ - 2*⟪f e.2 - N e,A e⟫ := by
    rw [norm_sub_sq_real,real_inner_comm (A e) (f e.2 - N e)]
    simp only [inner_sub_left,inner_sub_right]
    ring
  have s := G.inc.congr h
  rw [Law.sub (f := fun e => ‖M e.2 - N e‖^2 + 2*⟪M e.2 - A e,N e - f e.2⟫),
    Law.scale (c := 2) (f := fun e => ⟪f e.2 - N e,A e⟫),hz,mul_zero,sub_zero,
    Law.add (f := fun e => ‖M e.2 - N e‖^2),Law.scale] at s
  exact s

/-- One common partition supplies both cross bounds, with the size and repeat
estimates needed in the same argument. -/
theorem cross_partition {N k S : ℝ} (hk : tStar^300 ≤ k) (hn : k^(6*tStar^3) ≤ N)
    (hp : N/k^4 ≤ G.dP) (hq : 10^90 ≤ G.dQ) (np : (Fintype.card P : ℝ) ≤ N)
    (hs : 0 ≤ S) (a : TestSizes G ((S+1)/tau) (S+1) u v w)
    (s : CrossTests G (S+1) u v f g) :
    ∃ π : Partition Q, (π.size : ℝ) ≤ k^(5*tStar^3+1) ∧
      (π.size : ℝ) / G.dP ≤ 1/10^90 ∧ TestErrors G π ((S+1)/tau) (S+1) u v w ∧
      -cross G π u f ≤ 4*(6 + Real.sqrt 35 + 10)*(S+1) / Real.sqrt (tStar*tau) ∧
      |cross G π w g| ≤ 160*(S+1)/Real.sqrt tStar ∧
      -2*cross G π u f - 4*cross G π w g ≤ (1.03/10^14)*(S+1) ∧
      -4*cross G π w g ≤ (1.03/10^14)*(S+1) := by
  obtain ⟨π,hπ,rep,e⟩ := three_tests G hk hn hp hq np a
  obtain ⟨c,b⟩ := cross_bounds G π (by positivity) e s
  exact ⟨π,hπ,rep,e,c,b,cross_cost hs c b⟩

/-- Construct the numerical budget from the two unabsorbed estimates.
The partition errors determine both cross terms. The actual repeat term
uses the same partition and the two degree lower bounds. -/
def path_budget_of_tests {S E Δ L I T β cF eB : ℝ}
    (a : TestErrors G π ((S+1)/tau) (S+1) u v w)
    (s : CrossTests G (S+1) u v f g)
    (hs : 0 ≤ S) (he : 0 ≤ E) (hd : 0 ≤ Δ) (hi : 0 ≤ I) (hb : 0 ≤ eB)
    (ht : 0 ≤ T) (ht' : T ≤ S/tau + 200) (hβ : β ≤ 0.39) (hit : I ≤ 5*tau)
    (hF : cF ≤ 1.3*sigma^gamma*(S+I)+16*I)
    (hq : 10^90 ≤ G.dQ) (rep : (π.size : ℝ) / G.dP ≤ 1/10^90)
    (first : E+Δ+2*eB ≤ 8*cF+50*tau+
      (1/G.dQ+(π.size : ℝ)/G.dP)*(3*(T+S/sigma)+16*(S+I)) -
      2*cross G π u f - 4*cross G π w g)
    (second : L+Δ+2*eB ≤ 4*β+60*tau+8*cF+
      (1/G.dQ+(π.size : ℝ)/G.dP)*(3*(T+S/sigma)+16*(S+I)) -
      4*cross G π w g) :
    PathBudget S E Δ L I :=
  let bound := cross_bounds G π (by positivity) a s
  let repeats := repeat_cost (one_div_le_one_div_of_le (by norm_num) hq)
    rep hs hi hit ht ht'
  ⟨β,cross G π u f,cross G π w g,cF,eB,_,hs,he,hd,hi,hb,hβ,hit,hF,
    bound.1,bound.2,repeats.le,first,second⟩

end RichCircles.Quant.Vector
end
