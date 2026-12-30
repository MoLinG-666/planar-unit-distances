module
public import QuantPrediction
public import QuantActualGridScores

/-! Opposite bits measure the exact difference of the clipped orders. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.ActualGrid
open Cuts Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge Walk
open Finset MeasureTheory Disc
open scoped Classical
set_option maxHeartbeats 700000

private lemma swap_integral {T : Type} [Fintype T] (p : Law T) (μ : Measure ℝ)
    (f : T → ℝ → ℝ) (h : ∀ i, Integrable (f i) μ) :
    (∫ s, p.E (fun i => f i s) ∂μ) = p.E (fun i => ∫ s, f i s ∂μ) := by
  simp_rw [←toMass_E p]
  unfold Mass.E
  rw [integral_finsetSum (toMass p).set (f := fun i s => (toMass p).w i * f i s)
    (fun i _ => (h i).const_mul _)]
  simp only [integral_const_mul]

private lemma step_in (t : ℝ) (W : Set ℝ) (h : volume W ≠ ⊤) :
    IntegrableOn (fun s => bit (s < t)) W := by
  have e : (fun s => bit (s < t)) = (Set.Iio t).indicator (fun _ => (1:ℝ)) := by
    ext s
    by_cases a : s < t <;> simp [bit, Set.indicator,a]
  rw [e]
  exact (integrableOn_const h).indicator measurableSet_Iio

private lemma steps (x y s : ℝ) :
    bit (¬(s < x ↔ s < y)) = |bit (s < y)-bit (s < x)| := by
  by_cases a : s < x <;> by_cases b : s < y <;> norm_num [bit,a,b]

private lemma step_ordered {x y : ℝ} (e : x ≤ y) (W : Set ℝ) (h : volume W ≠ ⊤) :
    (∫ s in W, bit (¬(s < x ↔ s < y))) =
      |(∫ s in W, bit (s < y))-(∫ s in W, bit (s < x))| := by
  have g (s : ℝ) : bit (s < x) ≤ bit (s < y) := bitMono fun a => lt_of_lt_of_le a e
  simp_rw [steps, abs_of_nonneg (sub_nonneg.mpr (g _))]
  rw [integral_sub (step_in y W h) (step_in x W h)]
  exact (abs_of_nonneg (sub_nonneg.mpr (integral_mono (step_in x W h)
    (step_in y W h) g))).symm

variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
    (m : Reduction.Model G) (π : Partition Q)

/-- A clipped order, translated by minus the left endpoint. The translation
is common to the entire grid and disappears on subtraction. -/
def clipped : FieldOrder m := fun e v =>
  ∫ s in fullWindow m.layout π v, bit (s < (m.layout.sampler π).order v e)

lemma opposite_integral (v : Index m.K) (i : Path P Q) :
    (∫ s in fullWindow m.layout π v, opp (m.layout.Y π v s) i.1 (i.2,i.1.2)) =
      |clipped m π (i.2,i.1.2) v-clipped m π i.1 v| := by
  let x := (m.layout.sampler π).order v i.1
  let y := (m.layout.sampler π).order v (i.2,i.1.2)
  rcases le_total x y with e|e
  · exact step_ordered e _ (finiteWindow m.layout π v)
  rw [abs_sub_comm]
  refine Eq.trans ?_ (step_ordered e _ (finiteWindow m.layout π v))
  exact integral_congr_ae (Filter.Eventually.of_forall fun s =>
    congrArg bit (congrArg Not (propext iff_comm)))

lemma clipped_identity :
    (first G).E (changes m (clipped m π)) = total m.layout π (D G) := by
  let K := first G
  let p := weights m.primes
  let f (i : Path P Q) (v : Index m.K) :=
    |clipped m π (i.2,i.1.2) v-clipped m π i.1 v|
  have a := (toMass K).swap p f
  simp only [toMass_E] at a
  refine a.trans ?_
  apply Mass.cong
  intro v
  let F (i : Path P Q) (s : ℝ) := opp (m.layout.Y π v s) i.1 (i.2,i.1.2)
  have h (i : Path P Q) : IntegrableOn (F i) (fullWindow m.layout π v) := by
    unfold F opp Layout.Y
    simp_rw [steps]
    exact ((step_in _ _ (finiteWindow m.layout π v)).sub
      (step_in _ _ (finiteWindow m.layout π v))).abs
  have r (s : ℝ) : avg m.layout π v (D G) s = K.E (fun i => F i s) := by
    unfold avg D
    rw [Mass.const,gridOne,mul_one,bit_event]
    change _ = G.inc.E (fun e => (G.points e.2).E fun x => F (e,x) s)
    rw [G.byCenter]
    rfl
  simp_rw [r]
  rw [swap_integral _ _ F h]
  exact K.congr fun i => (opposite_integral m π v i).symm

def deviation (e : P × Q) := (weights m.primes).E fun v =>
  |clipped m π e v - (G.points e.2).E (fun x => clipped m π (x,e.2) v)|

theorem clipped_oscillation :
    total m.layout π (D G) ≤ 2*G.inc.E (deviation m π) := by
  rw [←clipped_identity]
  have h : (first G).E (changes m (clipped m π)) ≤
      (first G).E (fun i => deviation m π (i.2,i.1.2) + deviation m π i.1) := by
    apply Law.mono
    intro i
    unfold changes deviation
    rw [←Mass.add]
    exact Mass.mono _ fun v => (abs_sub_le _ ((G.points i.1.2).E
      (fun x => clipped m π (x,i.1.2) v)) _).trans_eq (by rw [abs_sub_comm _ (clipped m π i.1 v)])
  have z : (first G).E (fun i => deviation m π i.1) = G.inc.E (deviation m π) := by
    change G.inc.E (fun e => (G.points e.2).E (fun _ => deviation m π e)) = _
    simp only [Law.const]
  rw [Law.add,z] at h
  change _ ≤ G.inc.E (starAvg G (deviation m π)) + _ at h
  rwa [starAvg_mean,←two_mul] at h

end RichCircles.Quant.ActualGrid
end
