module

public import RichCircles.GridLocal
public import RichCircles.GridPrimitive

/-! A level has finitely many possible labellings. Use their probabilities,
so all pointwise combinatorial estimates are applied before averaging. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts

structure Params where
  H : ℝ
  δ : ℝ
  ρ : ℝ
  τ : ℝ
  η : ℝ
  hH : 1 ≤ H
  hd : 0 ≤ δ
  hr : 0 ≤ ρ
  hr1 : ρ ≤ 1
  ht : 0 ≤ τ
  he : 0 ≤ η

namespace Params
def cent (p : Params) := 4*p.δ+p.ρ
def small (p : Params) := (4*p.η+2*p.ρ)*p.H
def tail (p : Params) := 6*p.H
lemma cent0 (p : Params) : 0 ≤ p.cent := by unfold cent; linarith [p.hd,p.hr]
lemma small0 (p : Params) : 0 ≤ p.small :=
  mul_nonneg (by linarith [p.he,p.hr]) (by linarith [p.hH])
lemma tail0 (p : Params) : 0 ≤ p.tail := by unfold tail; linarith [p.hH]
end Params

structure Inside (P : Params) (f i z : ℝ) where
  G : Type
  law : Mass G
  unit : law.total = 1
  fail : G → ℝ
  dual : G → ℝ
  fail0 : ∀ g, 0 ≤ fail g
  fi : law.E fail = i
  dz : law.E dual = z
  pairs : ∀ g, Pairs P.H P.δ f (fail g) (dual g)

structure Outside (P : Params) (f i d : ℝ) where
  G : Type
  law : Mass G
  unit : law.total = 1
  fail : G → ℝ
  distinct : G → ℝ
  fail0 : ∀ g, 0 ≤ fail g
  fi : law.E fail = i
  dd : law.E distinct = d
  miss : ∀ g, Miss P.H P.η P.τ P.ρ f (fail g) (distinct g)

namespace Inside
variable {P : Params} {f i z : ℝ} (m : Inside P f i z)
include m in
theorem detect (hf : f ≤ 1/2) : f ≤ coeff P.H*(z+i+P.δ) := by
  have h := m.law.mono (f := fun _ => f) (fun g =>
    (m.pairs g).bound P.hH P.hd hf (m.fail0 g))
  rw [m.law.const,m.law.mul,m.law.add,m.law.add,m.law.const,m.unit,m.fi,m.dz] at h
  simpa only [mul_one] using h
end Inside

namespace Outside
variable {P : Params} {f i d : ℝ} (m : Outside P f i d)
include m in
theorem lower (hf : 0 ≤ f) (ht : f ≤ P.τ) : -P.small*f - P.tail*i ≤ d := by
  have h := m.law.mono (g := m.distinct) (fun g =>
    (m.miss g).bound P.hH P.he P.hr P.hr1 hf ht (m.fail0 g))
  rw [m.law.sub,m.law.const,m.law.mul,m.unit,m.fi,m.dd] at h
  unfold Params.small Params.tail
  linarith only [h]
end Outside

/-- On the central window the error in the square law is 4δ and deleting
repeated endpoints costs at most ρ. -/
structure Square (P : Params) (d gap : ℝ) where
  allScore : ℝ
  half : |allScore - (1/2)*gap| ≤ 4*P.δ
  repeatCost : allScore - d ≤ P.ρ

theorem Square.lower {P : Params} {d gap : ℝ} (m : Square P d gap) :
    (1/2)*gap ≤ d+P.cent := by
  unfold Params.cent
  linarith only [(abs_le.mp m.half).1,m.repeatCost]

end RichCircles.Cuts
end
