module
public import QuantDiscLayout
public import QuantNumBudget

/-! The lower bound on integrated discrepancy at infinity, for the
number-field realization of an arbitrary incidence graph and partition. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Disc
open Cuts Cuts.Arithmetic Cuts.Arithmetic.Layout Cuts.Arithmetic.Layout.ChartsAt
open Cuts.GridPatterns Walk Finset NumberField MeasureTheory
open scoped Classical

variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P] [Field K] [NumberField K]
variable {G : Graph P Q} (l : Layout G K) (π : Partition Q) (v : InfinitePlace K)

def placeCore : Core ((l.sampler π).ord (.inl v)) tau :=
  (coreExists ((l.sampler π).ord_one _) (by norm_num [tau]) (by norm_num [tau])).some

def paddedWindow := Set.Icc ((placeCore l π v).L - 100) ((placeCore l π v).R + 100)

omit [Nonempty P] in
lemma order_eq (e : Inc G) (j : Q) :
    (actual l π v e).order j = -Real.log (v (l.z e.val.1 - l.u (centerOf e.property j))) := by
  change -Real.log ‖l.Z' v (.inr (centerOf e.property j)) - l.Z' v (.inl e.val.1)‖ = _
  rw [norm_sub_rev, l.normZ]

lemma typical :
    (incMass G).E (fun e => prob (actual l π v e).ν
      (fun j => ¬(actual l π v e).padded (paddedWindow l π v) j)) ≤ 2*tau := by
  let B := l.sampler π
  let γ := placeCore l π v
  let g := fun x => bit (x < γ.L) + bit (γ.R < x)
  have h : (B.ord (.inl v)).E g ≤ 2*tau := by
    unfold g; rw [Mass.add]
    have hu := γ.upper
    unfold above at hu
    linarith only [γ.lower,hu]
  change (B.edges.push (B.order (.inl v))).E g ≤ _ at h
  rw [Mass.push_E, l.uniformEdge π, ←groupAverage π G] at h
  refine le_trans ?_ h
  rw [←incE G (fun e => (G.group π e.val).E fun j =>
    g (B.order (.inl v) (e.val.1,j))) _ (fun _ => rfl)]
  apply Mass.mono
  rintro ⟨⟨x,q⟩,hx⟩
  change (toMass (G.group π (x,q))).E _ ≤ (G.group π (x,q)).E _
  rw [toMass_E]
  have alt := groupCongr π hx (f := fun j => g (B.order (.inl v) (x,j)))
    (g := fun j => g ((actual l π v ⟨(x,q),hx⟩).order j)) (by
      intro j hj _
      rw [order_eq]
      change g (-Real.log (v (l.diff (x,j)))) = g (-Real.log (v (l.z x-l.u (centerOf hx j))))
      simp [Layout.diff,centerOf,hj])
  rw [alt]
  apply Walk.Law.mono
  intro j
  let a := (actual l π v ⟨(x,q),hx⟩).order j
  change bit (¬Set.Icc (a-100) (a+100) ⊆ Set.Icc (γ.L-100) (γ.R+100)) ≤
      bit (a < γ.L) + bit (γ.R < a)
  rcases lt_or_ge a γ.L with h|h
  · rw [bit_of h]
    exact (bit_le _).trans (le_add_of_nonneg_right (bit_nn _))
  rcases lt_or_ge γ.R a with h'|h'
  · rw [bit_of h']
    exact (bit_le _).trans (le_add_of_nonneg_left (bit_nn _))
  have hs := Set.Icc_subset_Icc (sub_le_sub_right h (100:ℝ)) (add_le_add_left h' 100)
  rw [bit_not (not_not.mpr hs)]
  exact add_nonneg (bit_nn _) (bit_nn _)

lemma sum_mean (z : P ⊕ Q → K) (s : ℝ) :
    (incMass G).E (fun e => (toMass (G.group π e.val)).E (fun j => meanAt π v e j z s)) =
      (patterns (.inl v) z s).E (GridPatterns.gap G π) := by
  let m := patterns (.inl v) z s
  simp only [meanAt]
  have he (e : Inc G) : (toMass (G.group π e.val)).E
      (fun j => m.E (discrepancy π e j)) =
      m.E (fun r => (toMass (G.group π e.val)).E fun j => discrepancy π e j r) :=
    Mass.swap _ _ _
  refine ((incMass G).cong he).trans ?_
  rw [Mass.swap]
  apply m.cong
  intro r
  let F := fun e : P × Q => lossAt G π r e e.2
  change _ = G.inc.E F
  rw [←groupAverage π G F]
  apply incE
  rintro ⟨⟨x,q⟩,hx⟩
  rw [toMass_E]
  apply groupCongr π hx
  intro j hj ht
  simp [discrepancy,F,centerOf,hj,lossAt,Graph.group,ht]

private lemma sum_integral {I : Type} (p : Mass I) {W : Set ℝ} (f : I → ℝ → ℝ)
    (h : ∀ i, IntegrableOn (f i) W) :
    (p.E fun i => ∫ s in W, f i s) = ∫ s in W, p.E fun i => f i s := by
  unfold Mass.E
  rw [integral_finsetSum _ (f := fun i s => p.w i * f i s)
    (fun i _ => (h i).const_mul _)]
  exact sum_congr rfl fun _ _ => (integral_const_mul _ _).symm

lemma integrated :
    (incMass G).E (fun e => (actual l π v e).ν.E
      (fun j => ∫ s in paddedWindow l π v, D l π v e j s)) =
      ∫ s in paddedWindow l π v, (l.rowGap π (.inl v) s + l.colGap π (.inl v) s) := by
  let f := fun e : Inc G => fun s => (actual l π v e).ν.E fun j => D l π v e j s
  have eq (e : Inc G) : (actual l π v e).ν.E (fun j => ∫ s in paddedWindow l π v,
      D l π v e j s) = ∫ s in paddedWindow l π v, f e s :=
    sum_integral _ (D l π v e) fun j => Dint l π v e j _ _
  simp_rw [eq]
  have hi (e : Inc G) : IntegrableOn (f e) (paddedWindow l π v) :=
    integrable_finsetSum (actual l π v e).ν.set (f := fun j s =>
      (actual l π v e).ν.w j * D l π v e j s) fun j _ => (Dint l π v e j _ _).const_mul _
  rw [sum_integral _ f hi]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro s
  change (incMass G).E (fun e => (toMass (G.group π e.val)).E fun j =>
    meanAt π v e j l.Z s + meanAt π v e j l.U (-s)) = _
  simp only [Mass.add,sum_mean π v]
  rfl

/-- Appendix A.6. Actual square grids, the original group and point laws,
and quantile windows of radius padding 100. There is no lower bound
hypothesis on group sizes and no generic-position assumption. -/
theorem actual_energy :
    7.5/10^10 < (infLaw K).E (fun v => ∫ s in paddedWindow l π v,
      (l.rowGap π (.inl v) s + l.colGap π (.inl v) s)) := by
  let μ := Edge.parallel (infLaw K) (incMass G)
  have hu : μ.total = 1 := by
    rw [Mass.total,Edge.parE]
    change (infLaw K).E (fun _ => (incMass G).total) = 1
    rw [incUnit,Mass.const,infUnit,mul_one]
  have h := integrated_energy (Q := fun _ => Q) (X := fun _ => P) μ hu
    (fun i => actual l π i.1 i.2) (fun i => paddedWindow l π i.1)
    (fun i => D l π i.1 i.2) (fun i => actual_window l π i.1 i.2 _ _) (by
      rw [Edge.parE]
      exact ((infLaw K).mono (g := fun _ => 2*tau) (typical l π)).trans_eq
        (by rw [Mass.const,infUnit,mul_one]))
  rw [Edge.parE] at h
  exact h.trans_eq ((infLaw K).cong (integrated l π))

/-- At finite places there is no padding. -/
def fullWindow : Index K → Set ℝ
  | .inl w₁ => paddedWindow l π w₁
  | .inr w₁ =>
    let c := (coreExists ((l.sampler π).ord_one (.inr w₁))
      (τ := tau) (by norm_num [tau]) (by norm_num [tau])).some
    Set.Icc c.L c.R

def centralEnergy := (weights (l.sampler π).primes).E (fun u => ∫ s in fullWindow l π u,
    (l.rowGap π u s + l.colGap π u s))

theorem central_energy : 7.5/10^10 < centralEnergy l π := by
  have h0 (r : PartitionBits (P ⊕ Q)) : 0 ≤ GridPatterns.gap G π r :=
    G.inc.nonneg (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
  apply (actual_energy l π).trans_le
  exact Arithmetic.inf_le (l.sampler π).primes (fun u => ∫ s in fullWindow l π u,
      (l.rowGap π u s + l.colGap π u s))
    fun _ => integral_nonneg fun _ => add_nonneg (Mass.nn _ h0) (Mass.nn _ h0)

theorem scale_growth {S Δ L I : ℝ} (p : PathBudget S (centralEnergy l π) Δ L I) :
    50000 < S := p.growth (central_energy l π)


end RichCircles.Quant.Disc
end
