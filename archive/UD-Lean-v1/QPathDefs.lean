module
public import QuantRemaining

/-! Common definitions for clipped path estimates on the original law. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Paths
open Cuts Walk Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge MeasureTheory Disc
open scoped Classical
set_option maxHeartbeats 700000
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
  (m : Reduction.Model G) (π : Partition Q) (v : Index m.K)

def core : Core ((m.layout.sampler π).ord v) tau :=
  (coreExists ((m.layout.sampler π).ord_one v) (τ := tau)
    (by norm_num [tau]) (by norm_num [tau])).some
def L := (core m π v).L - arch 100 v
def R := (core m π v).R + arch 100 v
def median := (core m π v).m
def major (s : ℝ) := if s < median m π v then patterns v m.layout.Z s
  else patterns v m.layout.U (-s)

lemma window : fullWindow m.layout π v = Set.Icc (L m π v) (R m π v) := by
  cases v
  · rfl
  · simp only [fullWindow,L,R,arch,sub_zero,add_zero]; rfl

lemma major_total (s : ℝ) : (major m π v s).total = 1 := by
  unfold major; split <;> exact patterns_one _ _ _

def T := (weights m.primes).E (fun u => R m π u - L m π u)

def central (x q y : P ⊕ Q) := ActualGrid.total m.layout π
  (fun t _ => testScore x q y t.1 + testScore x q y t.2)

def tails (x q y : P ⊕ Q) := (weights m.primes).E fun u =>
  ∫ s in (fullWindow m.layout π u)ᶜ, (major m π u s).E (testScore x q y)

def incident (e : P × Q) := ActualGrid.total m.layout π
  (fun t _ => bit (t.1 (.inl e.1) = t.1 (.inr e.2)) + bit (t.2 (.inl e.1) = t.2 (.inr e.2))-1)

def failure (e : P × Q) := (weights m.primes).E fun u =>
  ∫ s in (fullWindow m.layout π u)ᶜ, ActualGrid.avg m.layout π u
    (fun t b => bit (Edge.bad t.1 t.2 (ActualGrid.event b) e)) s

def costAt (e : P × Q) :=
  let a := (m.layout.sampler π).order v e
  arch (Real.sqrt 2 / 2 * Real.exp (-100) + 6*(bit (a < (core m π v).L) +
    bit ((core m π v).R < a))) v

def cost (e : P × Q) := (weights m.primes).E fun u => costAt m π u e

def defectAt (e f : P × Q) :=
  if h : (m.layout.sampler π).distinct (e,f) then
    Clipping.defect ((m.layout.sampler π).jump v ⟨(e,f),h⟩) (L m π v) (R m π v)
  else |R m π v + L m π v - Clipping.clamp (L m π v) (R m π v) ((m.layout.sampler π).order v e)
      - Clipping.clamp (L m π v) (R m π v) ((m.layout.sampler π).order v f)|

def defect (e f : P × Q) := (weights m.primes).E fun u => defectAt m π u e f
def Δ := (first G).E (fun i => defect m π i.1 (i.2,i.1.2))

end RichCircles.Quant.Paths
end
