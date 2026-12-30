module
public import QTailPrediction
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Tail
open Cuts Walk Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge MeasureTheory Disc QWin Finset
open Paths ActualGrid
open scoped Classical
set_option maxHeartbeats 900000
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
  (m : Reduction.Model G) (π : Partition Q) (v : Index m.K)
set_option linter.unusedSectionVars false

private lemma step_in (t : ℝ) (W : Set ℝ) (h : volume W ≠ ⊤) :
    IntegrableOn (fun s => bit (s < t)) W := by
  have e : (fun s => bit (s < t)) = (Set.Iio t).indicator (fun _ => (1:ℝ)) := by
    ext s
    by_cases a : s < t <;> simp [bit, Set.indicator,a]
  rw [e]
  exact (integrableOn_const h).indicator measurableSet_Iio


lemma edge_eq (e : P × Q) :
    edgeLog m e v - U m π e.1 v - V m π e.2 v + clipped m π e v =
    -((∫ s in out m π v, delta (ord m π v e) (median m π v) s) -
      (raw m π v (.inl e.1) + raw m π v (.inr e.2))) := by
  have k := stepIntegral (ord m π v e) (median m π v)
  have t := integral_add_compl (measWindow m.layout π v) k.1
  rw [k.2] at t
  have w : (∫ s in fullWindow m.layout π v, delta (ord m π v e) (median m π v) s) =
      clipped m π e v - aboveMed m π v :=
    integral_sub (step_in _ _ (finiteWindow _ _ _)) (step_in _ _ (finiteWindow _ _ _))
  rw [w,show ord m π v e = -edgeLog m e v from rfl] at t
  unfold U V out
  rw [show ord m π v e = -edgeLog m e v from rfl]
  linarith only [t]

lemma edge_one (h : High G) {x : P} {q : Q} (hx : G.edge x q) :
    edgeResidual m (U m π) (V m π) (clipped m π) (x,q) ≤
      2*C G (allM m π) (x,q) + Paths.failure m π (x,q) := by
  have t := (weights m.primes).mono fun u => signed_gap m π u h hx
  rw [Mass.add,Mass.mul] at t
  rw [C,pool_E m π h _ (both_ok _)]
  unfold edgeResidual
  refine le_trans (le_of_eq ((weights m.primes).cong (fun u => (congrArg abs (Tail.edge_eq m π u (x,q))).trans (abs_neg _)))) ?_
  exact t

lemma edge_bound (h : High G) :
    G.inc.E (edgeResidual m (U m π) (V m π) (clipped m π)) ≤
      2*(G.inc.E (C G (allM m π))+τerr m π) := by
  have t := Finish.onEdges (G:=G)
    (f:=edgeResidual m (U m π) (V m π) (clipped m π))
    (g:=fun e => 2*C G (allM m π) e + Paths.failure m π e)
    fun _ _ hx => edge_one m π h hx
  rw [Law.add, Law.scale,mean_failure] at t
  unfold τerr
  have i : 0 ≤ tailI m.layout π := τ_nonneg m π
  linarith only [t,i]

def massDev (e : P × Q) := (weights m.primes).E fun u => ∫ s in out m π u, dev m π u e s

lemma pred_one (h : High G) {x : P} {q : Q} (hx : G.edge x q) :
    |massDev m π (x,q) - (X G (allM m π) x + Y G (allM m π) q)| ≤
      2*C G (allM m π) (x,q) + Paths.failure m π (x,q) := by
  have t (u : Index m.K) :=
    gap_integral (A:=out m π u) (f:=dev m π u (x,q)) (stepIntegral _ _).1.abs
      ((Wint m π u h (.inl x)).add (Wint m π u h (.inr q)))
      (Jint m π u h (x,q)) (bad_int m π u hx) (perEdge m π u (x,q))
  have b := Finish.SiteData.avgAbs (weights m.primes) t
  simp only [Pi.add_apply,integral_add (Wint m π _ h _).integrableOn
    (Wint m π _ h _).integrableOn, Mass.sub,Mass.add,Mass.mul] at b
  rw [X,Y,C,pool_E m π h _ (miss_ok _),pool_E m π h _ (miss_ok _),pool_E m π h _ (both_ok _)]
  exact b

lemma mean_dev : G.inc.E (massDev m π) = endMass m π := by
  have eq (u : Index m.K) :
      (∫ s in out m π u, (m.layout.sampler π).fraction u s) =
        G.inc.E (fun e => ∫ s in out m π u, dev m π u e s) := by
    rw [←law_int G.inc _ (dev m π u) (fun e => (stepIntegral _ _).1.abs.integrableOn)]
    simp_rw [eqF]
    exact congrArg (fun f : ℝ → ℝ => ∫ s in out m π u, f s)
      (funext fun s => m.layout.edgeMinority π u s)
  change _ = (weights m.primes).E fun u => ∫ s in out m π u, (m.layout.sampler π).fraction u s
  simp_rw [eq]
  rw [swapLaw]
  rfl

lemma predicted (h : High G) :
    |G.μ.E (X G (allM m π)) + G.κ.E (Y G (allM m π)) - endMass m π| ≤
      2*(G.inc.E (C G (allM m π))+τerr m π) := by
  have t := Finish.onEdges (G:=G)
    (f:=fun e => |massDev m π e - (X G (allM m π) e.1 + Y G (allM m π) e.2)|)
    (g:=fun e => 2*C G (allM m π) e + Paths.failure m π e)
    fun _ _ hx => pred_one m π h hx
  have b := (G.inc.absE (fun e => massDev m π e - (X G (allM m π) e.1 + Y G (allM m π) e.2))).trans t
  rw [Law.sub,Law.add,point_mean,centre_mean,mean_dev,Law.add,Law.scale,mean_failure] at b
  rw [abs_sub_comm]
  unfold τerr
  have i : 0 ≤ tailI m.layout π := τ_nonneg m π
  linarith only [b,i]

end RichCircles.Quant.Tail
end
