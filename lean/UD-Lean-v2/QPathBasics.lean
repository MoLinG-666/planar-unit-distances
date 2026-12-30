module
public import QPathDefs

@[expose] public section
noncomputable section
namespace RichCircles.Quant.Paths
open Cuts Walk Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge MeasureTheory Disc
open scoped Classical
set_option maxHeartbeats 850000
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
  (m : Reduction.Model G) (π : Partition Q) (v : Index m.K)

lemma lr : L m π v ≤ median m π v ∧ median m π v ≤ R m π v := by
  have h : 0 ≤ arch 100 v := by cases v <;> simp [arch]
  unfold L R median
  exact ⟨(sub_le_self _ h).trans (core m π v).lm,
         (core m π v).mr.trans (le_add_of_nonneg_right h)⟩

lemma ordered : L m π v ≤ R m π v := (lr m π v).1.trans (lr m π v).2

lemma T_nonneg : 0 ≤ T m π :=
  Mass.nn _ fun u => sub_nonneg.mpr (ordered m π u)

lemma T_le : T m π ≤ m.S/tau + 200 := by
  have len (u : Index m.K) : tau * (R m π u - L m π u) ≤
      (∫ s, m.f u s) + tau * arch 200 u := by
    have ha : arch 200 u = 2*arch 100 u := by cases u <;> norm_num [arch]
    have b := (core m π u).length ((m.layout.sampler π).ord_one u)
    have e : minority ((m.layout.sampler π).ord u) = m.f u :=
      funext fun s => m.layout.edgeMinority π u s
    rw [e] at b
    unfold L R
    rw [ha]
    linarith only [b]
  have h := (weights m.primes).mono len
  rw [Mass.mul,Mass.add,Mass.mul,archAverage] at h
  change tau*T m π ≤ m.S + tau*200 at h
  rw [←sub_le_iff_le_add,le_div_iff₀ tau_pos]
  linarith only [h]

lemma cost_nonneg (e : P × Q) : 0 ≤ cost m π e := by
  apply Mass.nn
  intro u
  cases u
  · simp only [costAt,arch]
    exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (add_nonneg (bit_nn _) (bit_nn _)))
  · exact le_rfl

lemma mean_cost : G.inc.E (cost m π) ≤ 12.5*tau := by
  have h (u : Index m.K) : G.inc.E (fun e => costAt m π u e) ≤ arch (12.5*tau) u := by
    cases u with
    | inr w => simp only [costAt,arch,Law.const,le_refl]
    | inl w =>
      let c := core m π (.inl w)
      let B := m.layout.sampler π
      have hu : (B.ord (.inl w)).E (fun a => bit (a < c.L) + bit (c.R < a)) ≤ 2*tau := by
        rw [Mass.add]
        have hr := c.upper
        unfold above at hr
        linarith only [c.lower,hr]
      unfold Sampler.ord at hu
      rw [Mass.push_E,m.layout.uniformEdge π] at hu
      simp only [costAt,arch,Law.add,Law.const,Law.scale]
      rw [Law.add] at hu
      linarith only [hu,grid_tail.2.1]
  have a := (weights m.primes).mono h
  rw [archAverage,swapLaw _ G.inc (costAt m π)] at a
  exact a

lemma defect_nonneg (e f : P × Q) : 0 ≤ defect m π e f := by
  apply Mass.nn
  intro u
  unfold defectAt
  split <;> exact abs_nonneg _

lemma Δ_nonneg : 0 ≤ Δ m π :=
  (first G).nonneg fun _ => defect_nonneg _ _ _ _

lemma defect_repeat (e : P × Q) : defect m π e e ≤ T m π := by
  apply Mass.mono
  intro u
  have a : ¬(m.layout.sampler π).distinct (e,e) := fun h => h rfl
  rw [defectAt,dite_eq_right a]
  have w := ordered m π u
  rw [Clipping.clamp_eq w]
  have h : L m π u ≤ min (R m π u) (max (L m π u) ((m.layout.sampler π).order u e)) :=
    le_min w (le_max_left _ _)
  rw [abs_le]
  constructor <;> linarith only [h,min_le_left (R m π u) (max (L m π u) ((m.layout.sampler π).order u e))]

lemma mean_failure_nonneg (e : P × Q) : 0 ≤ failure m π e :=
  Mass.nn _ fun _ => integral_nonneg fun _ => Mass.nn _ fun _ => bit_nn _

lemma law_int {T : Type} [Fintype T] (p : Law T) (μ : Measure ℝ)
    (f : T → ℝ → ℝ) (h : ∀ i, Integrable (f i) μ) :
    (∫ s, p.E (fun i => f i s) ∂μ) = p.E (fun i => ∫ s, f i s ∂μ) := by
  simp_rw [←toMass_E p]
  unfold Mass.E
  rw [integral_finsetSum (toMass p).set (f := fun i s => (toMass p).w i * f i s)
    (fun i _ => (h i).const_mul _)]
  simp only [integral_const_mul]

lemma inc_congr {f g : P × Q → ℝ} (h : ∀ x q, G.edge x q → f (x,q) = g (x,q)) :
    G.inc.E f = G.inc.E g := Layout.incCongr h
end RichCircles.Quant.Paths
end
