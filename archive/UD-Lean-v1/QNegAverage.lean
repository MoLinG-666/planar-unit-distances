module
public import QNegIntegral
public import QPathMean

/-! Conditional averaging of the signed recovery identity. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Neg
open Cuts Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge Walk ActualGrid Paths
open Finset MeasureTheory NumberField Disc
open scoped Classical
set_option maxHeartbeats 800000

variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
    (m : Reduction.Model G) (π : Partition Q) (v : Index m.K)

omit [Nonempty P] in
lemma points_mono {q : Q} {f g : P → ℝ} (h : ∀ x, G.edge x q → f x ≤ g x) :
    (G.points q).E f ≤ (G.points q).E g := by
  trans (G.points q).E (fun j => min (f j) (g j))
  · exact le_of_eq (Layout.pointsCongr q fun x hx => (min_eq_left (h x hx)).symm)
  exact Law.mono _ fun _ => min_le_right _ _

def dAt (e : P × Q) :=
  |clipped m π e v - (G.points e.2).E (fun x => clipped m π (x,e.2) v)|

def dStar (e : P × Q) :=
  (G.points e.2).E (fun y => defectAt m π v e (y,e.2))

def u (G : Graph P Q) (e : P × Q) : Test P Q := fun t _ => |w₁ G t e.1 e.2|

lemma avg_signed (x : P) (q : Q) :
    |(G.points q).E (fun y => A m π v (sg x q y))| ≤ A m π v (u G (x,q)) := by
  rw [←A_law m π v (G.points q) (sg x q)]
  refine (A_abs _ _ _ _).trans ?_
  apply A_mono
  intro t b
  simp only [sg,Law.scale,abs_mul,u,w₁]
  by_cases h : event b (x,q) <;> norm_num [bit,h]

lemma mean_at (h : ∀ {x q y}, G.edge x q → G.edge y q →
    |clipped m π (x,q) v - clipped m π (y,q) v - A m π v (sg x q y)| ≤
    defectAt m π v (x,q) (y,q) + arch 2.2 v +
      2*(A m π v (badT (x,q)) + A m π v (badT (y,q)))) :
    G.inc.E (dAt m π v) ≤ G.inc.E (dStar m π v) + arch 2.2 v +
      4*A m π v (I G) + A m π v (abs₁ G) := by
  let F (e : P × Q) := A m π v (badT e)
  have z : G.inc.E (dAt m π v) ≤ G.inc.E (fun e => dStar m π v e + arch 2.2 v +
      2*(F e + starAvg G F e) + A m π v (u G e)) := by
    apply inc_mono G
    intro x q hx
    let p := G.points q
    let R := fun y => clipped m π (x,q) v - clipped m π (y,q) v - A m π v (sg x q y)
    have r : |p.E R| ≤ p.E (fun y => defectAt m π v (x,q) (y,q) + arch 2.2 v +
        2*(F (x,q) + F (y,q))) :=
      (p.absE _).trans (points_mono (G:=G) (fun y hy => h hx hy))
    simp only [R,p,Law.sub,Law.add,Law.const,Law.scale] at r
    have w := avg_signed m π v x q
    simp only [dAt,dStar,starAvg]
    rw [abs_le]
    obtain ⟨r₁,r₂⟩ := abs_le.mp r
    obtain ⟨w₁',w₂'⟩ := abs_le.mp w
    constructor <;> linarith only [r₁,r₂,w₁',w₂']
  have f : G.inc.E F = A m π v (I G) := mean_bad m π v _
  have eq : G.inc.E (fun e => A m π v (u G e)) = A m π v (abs₁ G) := by
    rw [←A_law m π v G.inc (u G)]
    congr 1
    funext t b
    rw [G.byCenter]
    rfl
  rw [Law.add,Law.add,Law.add,Law.const,Law.scale,Law.add,starAvg_mean,f,eq] at z
  linarith only [z]

lemma average (h : ∀ v : Index m.K, ∀ {x q y}, G.edge x q → G.edge y q →
    |clipped m π (x,q) v - clipped m π (y,q) v - A m π v (sg x q y)| ≤
    defectAt m π v (x,q) (y,q) + arch 2.2 v +
      2*(A m π v (badT (x,q)) + A m π v (badT (y,q)))) :
    G.inc.E (deviation m π) ≤ Δ m π + (2.2+2*4.4) + ActualGrid.total m.layout π (abs₁ G) := by
  have w := (weights m.primes).mono fun v => mean_at m π v (h v)
  rw [Mass.add,Mass.add,Mass.add,Mass.mul,archAverage,
      swapLaw _ G.inc (dAt m π),swapLaw _ G.inc (dStar m π)] at w
  have e : G.inc.E (fun i => (weights m.primes).E (fun v => dStar m π v i)) = Δ m π := by
    change _ = G.inc.E (fun i => (G.points i.2).E (fun y => defect m π i (y,i.2)))
    apply G.inc.congr
    intro i
    exact swapLaw _ _ (fun v y => defectAt m π v i (y,i.2))
  rw [e] at w
  change G.inc.E (deviation m π) ≤ Δ m π + 2.2 +
    4*ActualGrid.total m.layout π (I G) + ActualGrid.total m.layout π (abs₁ G) at w
  linarith only [w,failures m.layout π]

end RichCircles.Quant.Neg
end
