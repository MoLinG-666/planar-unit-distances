module

public import RichCircles.GridTotal

/-! Quantiles of the edge orders and single-edge grid errors. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts
open MeasureTheory Set
open scoped Classical
variable {P : Params} {X V : Type*}

def atypical (v : Site P X) (x : ℝ) :=
  ¬ (v.p.L+v.p.k.width ≤ x ∧ x+v.p.k.width ≤ v.p.R)

/-- b is a local error allowance, zero at a finite place. tail and full
below refer to a single edge of prescribed order. -/
structure Window (v : Site P X) (b : ℝ) where
  ord : Mass ℝ
  unit : ord.total = 1
  distribution : ∀ s, v.f s = min (ord.E fun a => bit (s < a)) (ord.E fun a => bit (a ≤ s))
  pos : 0 ≤ b
  diameter : v.pad ≤ b
  cap : v.p.cap ≤ b
  shift : v.p.k.tail ≤ P.τ*b
  extend : P.τ*v.p.k.width ≤ b
  core : ∀ᵐ s ∂volume, s ∈ Icc (v.p.L+v.p.k.width) (v.p.R-v.p.k.width) → P.τ ≤ v.f s
  lowerMass : ord.E (fun a => bit (a < v.p.L+v.p.k.width)) ≤ P.τ
  upperMass : ord.E (fun a => bit (v.p.R < a+v.p.k.width)) ≤ P.τ
  first : v.p.law.E (fun i => bit (atypical v (v.p.jump i).a)) ≤ ord.E (fun x => bit (atypical v x))
  second : v.p.law.E (fun i => bit (atypical v (v.p.jump i).b)) ≤ ord.E (fun x => bit (atypical v x))
  err : ℝ → ℝ → ℝ
  expected : ∀ᵐ s ∂volume, v.fail s = ord.E (fun x => err x s)
  nonneg : ∀ x s, 0 ≤ err x s
  int : ∀ x, Integrable (err x)
  full : ∀ x, (∫ s, err x s) ≤ b
  tail : ∀ x, ¬atypical v x → (∫ s, (Icc v.p.L v.p.R)ᶜ.indicator (err x) s) ≤ P.τ*b

namespace Window
variable {v : Site P X} {b : ℝ} (w : Window v b)

lemma rare : w.ord.E (fun a => bit (atypical v a)) ≤ 2*P.τ := by
  have h : w.ord.E (fun a => bit (atypical v a)) ≤ w.ord.E (fun a =>
      bit (a < v.p.L+v.p.k.width) + bit (v.p.R < a+v.p.k.width)) := by
    apply w.ord.mono
    intro x
    by_cases h : x < v.p.L+v.p.k.width
    · rw [bit_of h]; exact (bit_le _).trans (le_add_of_nonneg_right (bit_nn _))
    by_cases k : v.p.R < x+v.p.k.width
    · rw [bit_of k]; exact (bit_le _).trans (le_add_of_nonneg_left (bit_nn _))
    rw [bit_not (show ¬atypical v x from not_not.mpr ⟨le_of_not_gt h,le_of_not_gt k⟩)]
    exact add_nonneg (bit_nn _) (bit_nn _)
  rw [Mass.add] at h
  linarith only [h,w.lowerMass,w.upperMass]

include w
lemma endCost : v.p.endCost ≤ 6*P.τ*b := by
  have h := v.p.bad_edges P.τ (atypical v) (fun _ hx => not_not.mp hx)
    (w.first.trans w.rare) (w.second.trans w.rare)
  linarith only [h,w.shift,mul_le_mul_of_nonneg_right w.cap P.ht]

lemma size : P.τ*v.width ≤ v.S + 2*b := by
  let l := v.p.L+v.p.k.width
  let r := v.p.R-v.p.k.width
  by_cases h : l ≤ r
  · have he : ∀ᵐ s ∂volume, P.τ*segment l r s ≤ v.f s := by
      filter_upwards [w.core] with s h0
      by_cases a : s ∈ Icc l r
      · rw [segIn a.1 a.2,mul_one]; exact h0 a
      · rw [segment,indicator_of_notMem a,mul_zero]; exact v.f0 s
    have hh := integral_mono_ae ((segInt l r).const_mul P.τ) v.fi he
    rw [integral_const_mul,segLen _ _ h] at hh
    unfold l r at hh
    unfold Site.S Site.width
    linarith only [hh,w.extend]
  · have h1 := mul_le_mul_of_nonneg_left (le_of_not_ge h) P.ht
    unfold l r at h1
    unfold Site.width
    linarith only [h1,w.extend,v.S0]

lemma failure : v.totalFail ≤ b := by
  unfold Site.totalFail
  rw [integral_congr_ae w.expected,w.ord.integral w.err w.int]
  exact (w.ord.mono (g := fun _ => b) w.full).trans (by rw [w.ord.const,w.unit,mul_one])

lemma outside : v.outside ≤ 3*P.τ*b := by
  let T := (Icc v.p.L v.p.R)ᶜ
  let F := fun x => T.indicator (w.err x)
  have hi (x) : Integrable (F x) := (w.int x).indicator measurableSet_Icc.compl
  have eq : v.tailFail =ᵐ[volume] fun s => w.ord.E fun x => F x s := by
    filter_upwards [w.expected] with s h
    change T.indicator v.fail s = _
    by_cases ht : s ∈ T
    · simpa only [F,indicator_of_mem ht] using h
    · simp only [F,indicator_of_notMem ht,Mass.const,zero_mul]
  have each (x) : (∫ s, F x s) ≤ P.τ*b + b*bit (atypical v x) := by
    by_cases h : atypical v x
    · have hle : F x ≤ w.err x := by
        intro s
        by_cases k : s ∈ T
        · exact le_of_eq (indicator_of_mem k _)
        · exact (indicator_of_notMem k _).trans_le (w.nonneg x s)
      rw [bit_of h,mul_one]
      exact ((integral_mono (hi x) (w.int x) hle).trans (w.full x)).trans
        (le_add_of_nonneg_left (mul_nonneg P.ht w.pos))
    · rw [bit_not h,mul_zero,add_zero]
      exact w.tail x h
  unfold Site.outside
  rw [integral_congr_ae eq,w.ord.integral F hi]
  have he := w.ord.mono each
  rw [Mass.add,Mass.const,w.unit,Mass.mul] at he
  linarith only [he,mul_le_mul_of_nonneg_left w.rare w.pos]
end Window
end RichCircles.Cuts
end
