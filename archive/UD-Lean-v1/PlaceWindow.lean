module
public import PlaceSite

/-! All fields of the existing Window and Budget structures are
proved here. No quantile, triangle, height or tail assumption is used. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Set Filter Real
open scoped Classical
variable {K I E : Type*} [Field K] [NumberField K] [Fintype E] {P : Params}
namespace Sampler

variable {B : Sampler K I E} {a : Scale P} {v : Index K}
namespace Observed
variable (o : B.Observed a v) (hr : B.repeats ≤ P.ρ)

def window : Window (o.site hr) (arch P.H v) where
  ord := B.ord v
  unit := B.ord_one v
  distribution _ := rfl
  pos := (rules a v).pad0.trans (rules a v).pad_le
  diameter := (rules a v).pad_le
  cap := le_rfl
  shift := (rules a v).shift
  extend := (rules a v).extend
  core := by
    change ∀ᵐ s ∂volume, s ∈ Icc ((B.core a v).L - (rules a v).k.width + (rules a v).k.width)
      ((B.core a v).R + (rules a v).k.width - (rules a v).k.width) → P.τ ≤ B.fraction v s
    rw [sub_add_cancel,add_sub_cancel_right]
    exact (B.core a v).ae_core
  lowerMass := by
    change (B.ord v).E (fun x => bit (x < (B.core a v).L - (rules a v).k.width +
      (rules a v).k.width)) ≤ P.τ
    rw [sub_add_cancel]; exact (B.core a v).lower.le
  upperMass := by
    change (B.ord v).E (fun x => bit ((B.core a v).R + (rules a v).k.width <
      x + (rules a v).k.width)) ≤ P.τ
    simp only [add_lt_add_iff_right]
    exact (B.core a v).upper.le
  first := by
    rw [ord,Mass.push_E]
    exact B.first_le (fun e => bit (atypical (o.site hr) (B.order v e))) (fun _ => bit_nn _)
  second := by
    rw [ord,Mass.push_E]
    exact B.second_le (fun e => bit (atypical (o.site hr) (B.order v e))) (fun _ => bit_nn _)
  err := (rules a v).err
  expected := Eventually.of_forall fun _ => rfl
  nonneg := (rules a v).nonneg
  int := (rules a v).int
  full := (rules a v).full
  tail x hx := (rules a v).tail x (B.place a v).L (B.place a v).R
    (not_not.mp hx).1 (not_not.mp hx).2

theorem rare : (B.ord v).E (fun x => bit (atypical (o.site hr) x)) ≤ 2*P.τ :=
  (o.window hr).rare

include o hr in
theorem rarePaths : B.paths.E (B.place a v).bad ≤ 4*P.τ := by
  exact (o.window hr).badMass

theorem duration :
    P.τ*(o.site hr).width ≤ (o.site hr).S + 2*P.τ*arch (log (1/P.τ)) v := by
  have h := (B.core a v).length (B.ord_one v)
  change P.τ*((B.core a v).R + (rules a v).k.width -
    ((B.core a v).L - (rules a v).k.width)) ≤
    (∫ s, minority (B.ord v) s) + 2*P.τ*arch (log (1/P.τ)) v
  rw [exactWidth]
  linarith only [h]

theorem median :
    (o.site hr).S = B.edges.E (fun e => |B.order v e-(B.core a v).m|) :=
  ((B.core a v).deviation (B.ord_one v)).trans (B.edges.push_E (B.order v) _)
end Observed

structure Profile (B : Sampler K I E) (P : Params) where
  scale : Scale P
  repeats : B.repeats ≤ P.ρ
  observed : ∀ v, B.Observed scale v

namespace Profile
variable (g : B.Profile P)

def system : System (Index K) B.Path where
  par := P
  weight := B.weight
  atV v := (g.observed v).site g.repeats
  paths := B.paths
  common _ := rfl
  formula := B.formula

def budget : Budget g.system P.H where
  b := arch P.H
  window v := (g.observed v).window g.repeats
  total := (archAverage B.primes P.H).le
  H := rfl
  widthRule := g.scale.rate
  small := g.scale.half.trans (by norm_num)

theorem median :
    g.system.S = B.weight.E (fun v => B.edges.E (fun e => |B.order v e-(B.core g.scale v).m|)) :=
  B.weight.cong fun v => (g.observed v).median g.repeats

theorem duration :
    g.system.width ≤ g.system.S/P.τ + 2*log (1/P.τ) := by
  have h := B.weight.mono fun v => (g.observed v).duration g.repeats
  rw [Mass.mul,Mass.add,Mass.mul] at h
  have hh : B.weight.E (arch (log (1/P.τ))) = log (1/P.τ) := archAverage _ _
  rw [hh] at h
  rw [← sub_le_iff_le_add,le_div_iff₀ g.scale.pos]
  change P.τ*g.system.width ≤ g.system.S + 2*P.τ*log (1/P.τ) at h
  linarith only [h]

theorem costs : g.system.failures ≤ P.H ∧ g.system.outside ≤ 3*P.τ*P.H ∧
    g.system.edgeCost ≤ 6*P.τ*P.H :=
  ⟨g.budget.fail,g.budget.outside,g.budget.ends⟩

theorem arbitrary (t : Index K → ℝ) :
    (1/2)*B.weight.E (fun v => (g.system.atV v).gap (t v)) +
      B.weight.E (fun v => (B.place g.scale v).gain (t v)) ≤
    P.H + Budget.error P.H P.τ P.η * (g.system.S+1) +
      4*P.τ * B.weight.E (fun v => |t v - (B.place g.scale v).project (t v)|) :=
  g.budget.realCuts (fun v => (rules g.scale v).width0) t

end Profile
end Sampler
end RichCircles.Cuts.Arithmetic
end
