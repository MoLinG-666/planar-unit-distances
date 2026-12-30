module

public import RichCircles.GridRepeat

/-! Transport the simultaneous square law to the window inputs. -/
@[expose] public section
noncomputable section
namespace RichCircles.Walk
open RichCircles.Cuts
open scoped Classical
variable {P Q L : Type*}

lemma scoreUpper (a b c : L) : pathScore a b c ≤ 1 := by
  unfold pathScore eqScore
  split_ifs <;> norm_num

def off (x y : P) (s : ℝ) := if x = y then 0 else s

lemma scoreDelete (x y : P) (a b c : L) :
    pathScore a b c ≤ off x y (pathScore a b c) + eqScore x y := by
  by_cases h : x = y
  · simpa [off,eqScore,h] using scoreUpper a b c
  · simp [off,eqScore,h]

namespace Graph
variable [Fintype P] [Fintype Q] [Nonempty P] (G : Graph P Q)
variable (π : Partition Q) (f : P → L) (b : Q → L)

def distinctScore :=
  G.inc.E fun e => (1/2)*((G.points e.2).E (fun x =>
    off e.1 x (pathScore (f e.1) (b e.2) (f x))) +
    (G.group π e).E (fun q => off e.2 q (pathScore (b e.2) (f e.1) (b q))))

lemma deleteBound :
    G.paths π f b pathScore - G.distinctScore π f b ≤ 1/G.dQ+(π.size : ℝ)/G.dP := by
  let r (e : P × Q) := (G.points e.2).E (fun y => eqScore e.1 y)
  let c (e : P × Q) := (G.group π e).E (fun q => eqScore e.2 q)
  have h1 : G.inc.E r ≤ 1/G.dQ := by
    simpa only [one_mul,Law.const,mul_one] using G.firstWeighted (fun _ => 1) (fun _ => zero_le_one)
  have h2 : G.inc.E c ≤ (π.size : ℝ)/G.dP := by
    simpa only [one_mul,Law.const,mul_one] using G.secondWeighted π (fun _ => 1) (fun _ => zero_le_one)
  have he : G.paths π f b pathScore ≤ G.distinctScore π f b +
      (1/2)*(G.inc.E r+G.inc.E c) := by
    rw [paths,distinctScore,← G.inc.add r c,← G.inc.scale,← G.inc.add]
    apply G.inc.mono
    intro e
    have hr := (G.points e.2).mono fun x => scoreDelete e.1 x (f e.1) (b e.2) (f x)
    have hc := (G.group π e).mono fun q => scoreDelete e.2 q (b e.2) (f e.1) (b q)
    rw [Law.add] at hr hc
    unfold r c
    linarith only [hr,hc]
  have h3 := div_nonneg zero_le_one G.posQ.le
  have h4 : 0 ≤ (π.size : ℝ)/G.dP := div_nonneg (by positivity) G.posP.le
  linarith only [h1,h2,h3,h4,he]

/-- Every relabelling of both sides, using the partition fixed in the walk
proof, gives the required distinct-path central estimate. -/
def squareData [Fintype L] (p : Params) (good : G.Good p.δ π)
    (rep : 1/G.dQ+(π.size : ℝ)/G.dP ≤ p.ρ) :
    Square p (G.distinctScore π f b) (G.squareGap π f b) where
  allScore := G.paths π f b pathScore
  half := G.gridEstimate π f b good
  repeatCost := (G.deleteBound π f b).trans rep

end Graph
end RichCircles.Walk

namespace RichCircles.Cuts
variable {Y : Type*} {P : Params}

def Square.average (μ : Mass Y) (h : μ.total = 1) (d g : Y → ℝ)
    (m : ∀ i, Square P (d i) (g i)) : Square P (μ.E d) (μ.E g) where
  allScore := μ.E (fun i => (m i).allScore)
  half := by
    have hl := μ.mono (f := fun _ => -(4*P.δ)) (fun i => (abs_le.mp (m i).half).1)
    have hu := μ.mono (g := fun _ => 4*P.δ) (fun i => (abs_le.mp (m i).half).2)
    rw [Mass.const,h,mul_one,Mass.sub,Mass.mul] at hl hu
    exact abs_le.mpr ⟨hl,hu⟩
  repeatCost := by
    have he := μ.mono (g := fun _ => P.ρ) (fun i => (m i).repeatCost)
    rwa [Mass.const,h,mul_one,Mass.sub] at he

end RichCircles.Cuts
end
