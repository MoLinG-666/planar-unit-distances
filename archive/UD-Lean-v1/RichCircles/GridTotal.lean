module

public import RichCircles.GridWindow

/-! Sum over the finite set of active places. The path measure is fixed
before all the cuts. The product formula is used path by path. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts
open MeasureTheory
variable {P : Params} {X V : Type*}

lemma Site.finalBound (v : Site P X) :
    v.F ≤ coeff P.H*(v.D+v.totalFail+(P.δ+P.τ)*v.S) := by
  have hh : 1 ≤ coeff P.H := by
    unfold coeff; linarith only [one_le_pow₀ (n := 4) P.hH]
  have hc : 0 ≤ coeff P.H := by linarith
  have hp : ∀ᵐ s ∂volume, v.f s ^ 2 ≤ coeff P.H *
      (v.f s*v.Z s + v.fail s + (P.δ+P.τ)*v.f s) := by
    filter_upwards [v.central] with s h
    have a := v.f0 s
    have b := v.f1 s
    have c := v.i0 s
    have d := P.hd
    have e := P.ht
    by_cases w : v.p.center s
    · obtain ⟨⟨m⟩,_⟩ := h w
      have g := mul_le_mul_of_nonneg_right (m.detect b) a
      linarith only [g,mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left c (show v.f s ≤ 1 by linarith)) hc,
        mul_nonneg hc (mul_nonneg e a)]
    · have hτ := (v.off _ w).2.2.2
      have hz := v.z0 s
      calc
        _ ≤ P.τ*v.f s := by rw [sq]; exact mul_le_mul_of_nonneg_right hτ a
        _ ≤ _ := le_trans (le_mul_of_one_le_left (mul_nonneg e a) hh)
          (mul_le_mul_of_nonneg_left (by linarith [mul_nonneg a hz,mul_nonneg d a]) hc)
  have h1 := v.fzi.add v.ii
  have h2 := v.fi.const_mul (P.δ+P.τ)
  have h := integral_mono_ae v.f2i ((h1.add h2).const_mul (coeff P.H)) hp
  erw [integral_const_mul,integral_add h1 h2,integral_add v.fzi v.ii,integral_const_mul] at h
  exact h

structure System (V X : Type*) where
  par : Params
  weight : Mass V
  atV : V → Site par X
  paths : Mass X
  common : ∀ v, (atV v).p.law = paths
  formula : ∀ i, weight.E (fun v => ((atV v).p.jump i).base) = 0

namespace System
variable (a : System V X)

def S := a.weight.E fun v => (a.atV v).S
def F := a.weight.E fun v => (a.atV v).F
def D := a.weight.E fun v => (a.atV v).D
def energy := a.weight.E fun v => (a.atV v).energy
def loss := a.weight.E fun v => (a.atV v).loss
def cost := a.weight.E fun v => (a.atV v).p.cap
def edgeCost := a.weight.E fun v => (a.atV v).p.endCost
def padding := a.weight.E fun v => (a.atV v).pad
def failures := a.weight.E fun v => (a.atV v).totalFail
def width := a.weight.E fun v => (a.atV v).width
def outside := a.weight.E fun v => (a.atV v).outside

lemma S0 : 0 ≤ a.S := a.weight.nn fun v => (a.atV v).S0
lemma F0 : 0 ≤ a.F := a.weight.nn fun v => (a.atV v).F0
lemma D0 : 0 ≤ a.D := a.weight.nn fun v => (a.atV v).D0
lemma energy0 : 0 ≤ a.energy :=
  a.weight.nn fun v => add_nonneg (integral_nonneg (a.atV v).r0)
    (integral_nonneg (a.atV v).c0)

lemma zero : a.weight.E (fun v => (a.atV v).p.base) = 0 := by
  simp only [Place.base,a.common]
  rw [a.weight.swap a.paths (fun v i => ((a.atV v).p.jump i).base)]
  simp only [a.formula,Mass.const,zero_mul]

theorem uniformUpper (t : V → ℝ) :
    a.weight.E (fun v => (a.atV v).p.score (t v)) +
    a.weight.E (fun v => (a.atV v).p.gain (t v)) ≤ a.cost := by
  have h := a.weight.mono (fun v => (a.atV v).p.upper (t v))
  rwa [a.weight.add,a.weight.add,a.zero,zero_add] at h

theorem uniformLower (t : V → ℝ) (ht : ∀ v, (a.atV v).p.center (t v)) :
    (1/2)*a.weight.E (fun v => (a.atV v).gap (t v)) ≤
    a.weight.E (fun v => (a.atV v).p.score (t v)) + a.loss := by
  have h := a.weight.mono fun v => (a.atV v).lower (ht v)
  rwa [a.weight.mul,a.weight.add] at h

/-- All vectors of cuts use exactly the same right hand side. -/
theorem uniformCuts (t : V → ℝ) (ht : ∀ v, (a.atV v).p.center (t v)) :
    (1/2)*a.weight.E (fun v => (a.atV v).gap (t v)) +
    a.weight.E (fun v => (a.atV v).p.gain (t v)) ≤ a.cost + a.loss := by
  linarith only [a.uniformUpper t,a.uniformLower t ht]

lemma lossEq : a.loss = a.par.cent * a.width + a.par.small * a.S + a.par.tail * a.outside := by
  unfold loss Site.loss
  rw [a.weight.add,a.weight.add,a.weight.mul,a.weight.mul,a.weight.mul]
  rfl

theorem both : a.energy ≤ 4*(a.edgeCost + a.loss) := by
  have h := a.weight.mono (fun v => (a.atV v).both)
  rwa [a.weight.mul,a.weight.add,a.weight.add,a.zero,zero_add] at h

theorem doubleBound {ε : ℝ} (he : 0 < ε) :
    ε*a.D ≤ (ε*a.par.ρ + ε^2)*a.S + ε*a.padding + a.cost + a.loss := by
  have h := a.weight.mono fun v => (a.atV v).doubles he
  unfold Site.B at h
  rw [a.weight.mul,a.weight.add,a.weight.add,a.weight.mul,a.weight.mul,a.weight.add,
    a.weight.add,a.zero] at h
  unfold D S padding cost loss
  linarith only [h]

theorem minority :
    a.F ≤ coeff a.par.H * (a.D + a.failures + (a.par.δ+a.par.τ)*a.S) := by
  have h := a.weight.mono (fun v => (a.atV v).finalBound)
  rwa [a.weight.mul,a.weight.add,a.weight.add,a.weight.mul] at h
end System
end RichCircles.Cuts
end
