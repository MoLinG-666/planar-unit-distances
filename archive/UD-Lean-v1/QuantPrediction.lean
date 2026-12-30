module
public import QuantRestoration

/-! Turning errors on incidences into a bound on the rotation residual.
The centre potential need not be small. It cancels in the subtraction. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant
open Cuts Walk Cuts.Arithmetic
open scoped Classical
set_option maxHeartbeats 600000
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
variable (m : Reduction.Model G)
abbrev FieldOrder (m : Reduction.Model G) := P × Q → Index m.K → ℝ

def edgeLog (e : P × Q) (v : Index m.K) :=
  Real.log ((md v).ab (m.layout.diff e))

def edgeResidual (U : P → Index m.K → ℝ) (V : Q → Index m.K → ℝ)
    (A : FieldOrder m) (e : P × Q) :=
  (weights m.primes).E fun v => |edgeLog m e v - U e.1 v - V e.2 v + A e v|

def changes (A : FieldOrder m) (i : Path P Q) :=
  (weights m.primes).E fun v => |A (i.2,i.1.2) v-A i.1 v|

lemma drop_center (U : P → Index m.K → ℝ) (V : Q → Index m.K → ℝ)
    (A : FieldOrder m) (i : Path P Q) :
    cost m U i ≤ changes m A i + edgeResidual m U V A i.1 +
      edgeResidual m U V A (i.2,i.1.2) := by
  unfold cost changes edgeResidual
  rw [←Mass.add,←Mass.add]
  apply Mass.mono
  intro v
  let a := (i.2,i.1.2)
  have o (e : P × Q) := ((md v).ab.pos (m.layout.diffNZ e)).ne'
  rw [rot,Finish.SiteData.ratio,map_div₀,Real.log_div (o a) (o i.1)]
  let E (e : P × Q) := edgeLog m e v - U e.1 v - V e.2 v + A e v
  change |edgeLog m a v-edgeLog m i.1 v - U i.2 v + U i.1.1 v| ≤
    |A a v - A i.1 v| + |E i.1| + |E a|
  have eq : edgeLog m a v-edgeLog m i.1 v - U i.2 v + U i.1.1 v =
      -((A a v-A i.1 v)+E i.1-E a) := by
    unfold E a; ring
  rw [eq,abs_neg]
  exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)

lemma mean_prediction (U : P → Index m.K → ℝ) (V : Q → Index m.K → ℝ)
    (A : FieldOrder m) {cR I D₁ : ℝ}
    (ha : G.inc.E (edgeResidual m U V A) ≤ 2*(cR+I))
    (hb : (first G).E (changes m A) ≤ D₁) :
    (first G).E (cost m U) ≤ D₁+4*(cR+I) := by
  let E := edgeResidual m U V A
  have r : (first G).E (fun i => E i.1) = G.inc.E E := by
    change G.inc.E (fun e => (G.points e.2).E (fun _ => E e)) = _
    simp only [Law.const]
  have x : (first G).E (fun i => E (i.2,i.1.2)) = G.inc.E E := starAvg_mean G E
  have b := (first G).mono (drop_center m U V A)
  rw [Law.add,Law.add,r,x] at b
  change G.inc.E E ≤ _ at ha
  linarith only [ha,hb,b]

end RichCircles.Quant
end
