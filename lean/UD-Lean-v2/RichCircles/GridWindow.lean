module

public import RichCircles.GridLevel

/-! A window at one place. gapR and gapC are extended by zero off the
window. Setting both gaps to zero at R fixes a harmless endpoint convention. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts
open MeasureTheory Set
open scoped Classical
variable {X : Type*} {P : Params}

structure Site (P : Params) (X : Type*) where
  p : Place X
  chart : Charts p.k
  f : ℝ → ℝ
  Z : ℝ → ℝ
  fail : ℝ → ℝ
  gapR : ℝ → ℝ
  gapC : ℝ → ℝ
  pad : ℝ
  pad0 : 0 ≤ pad
  f0 : ∀ s, 0 ≤ f s
  f1 : ∀ s, f s ≤ 1/2
  i0 : ∀ s, 0 ≤ fail s
  z0 : ∀ s, 0 ≤ Z s
  z1 : ∀ s, Z s ≤ 1
  r0 : ∀ s, 0 ≤ gapR s
  c0 : ∀ s, 0 ≤ gapC s
  fi : Integrable f
  f2i : Integrable (fun s => f s ^ 2)
  fzi : Integrable (fun s => f s * Z s)
  ii : Integrable fail
  ri : Integrable gapR
  ci : Integrable gapC
  off : ∀ s, ¬p.center s → gapR s = 0 ∧ gapC s = 0 ∧ Z s = 0 ∧ f s ≤ P.τ
  tip : gapR p.R = gapC p.R
  diameter : ∀ s, p.center s → Z s ≤ P.ρ + p.law.E (fun i => (p.jump i).possible pad s)
  central : ∀ᵐ s ∂volume, p.center s → Nonempty (Inside P (f s) (fail s) (Z s)) ∧
    Nonempty (Square P (p.row chart s) (gapR s)) ∧ Nonempty (Square P (p.col chart s) (gapC s))
  external : ∀ᵐ s ∂volume, ¬p.center s → Nonempty (Outside P (f s) (fail s)
    (if s < p.L then p.row chart s else p.col chart s))

namespace Site
variable (v : Site P X)

def S := ∫ s, v.f s
def F := ∫ s, v.f s ^ 2
def D := ∫ s, v.f s * v.Z s
def totalFail := ∫ s, v.fail s
def tailFail := (Icc v.p.L v.p.R)ᶜ.indicator v.fail
def outside := ∫ s, v.tailFail s
def width := v.p.R-v.p.L
def loss := P.cent*v.width + P.small*v.S + P.tail*v.outside
def gap (t : ℝ) := ∫ s, choose t v.gapR v.gapC s
def energy := (∫ s, v.gapR s) + (∫ s, v.gapC s)
def B := v.p.base + v.p.cap + v.loss

lemma S0 : 0 ≤ v.S := integral_nonneg v.f0
lemma F0 : 0 ≤ v.F := integral_nonneg (fun _ => sq_nonneg _)
lemma D0 : 0 ≤ v.D := integral_nonneg (fun s => mul_nonneg (v.f0 s) (v.z0 s))
lemma outI : Integrable v.tailFail := v.ii.indicator measurableSet_Icc.compl
lemma out0 (s : ℝ) : 0 ≤ v.tailFail s := indicator_nonneg (fun t _ => v.i0 t) _
lemma gap0 (t : ℝ) : 0 ≤ v.gap t := by
  apply integral_nonneg
  intro s
  unfold choose
  split
  · exact v.r0 s
  · exact v.c0 s
lemma gapI (t : ℝ) : Integrable (choose t v.gapR v.gapC) := by
  have he : choose t v.gapR v.gapC = (Iio t).indicator v.gapR + (Iio t)ᶜ.indicator v.gapC := by
    funext s; by_cases h : s < t
    · simp [choose,h]
    · simp [choose,h,le_of_not_gt h]
  rw [he]
  exact (v.ri.indicator measurableSet_Iio).add (v.ci.indicator measurableSet_Iio.compl)

lemma lowerPoint {t : ℝ} (ht : v.p.center t) :
    ∀ᵐ s ∂volume, (1/2)*choose t v.gapR v.gapC s ≤
      choose t (v.p.row v.chart) (v.p.col v.chart) s +
      P.cent*segment v.p.L v.p.R s + P.small*v.f s + P.tail*v.tailFail s := by
  filter_upwards [v.central,v.external] with s h1 h2
  have hm := mul_nonneg P.small0 (v.f0 s)
  have hn := mul_nonneg P.tail0 (v.out0 s)
  by_cases h : v.p.center s
  · obtain ⟨_,⟨a⟩,⟨b⟩⟩ := h1 h
    rw [segIn h.1 h.2]
    by_cases w : s < t
    · simp only [choose,w,ite_true]; linarith only [a.lower,hm,hn]
    · simp only [choose,w,ite_false]; linarith only [b.lower,hm,hn]
  · obtain ⟨m⟩ := h2 h
    obtain ⟨r,c,_,f⟩ := v.off s h
    have low := m.lower (v.f0 s) f
    have he : v.tailFail s = v.fail s := indicator_of_mem
      (show s ∈ (Icc v.p.L v.p.R)ᶜ from h) _
    have hl := mul_nonneg P.cent0 (segPos v.p.L v.p.R s)
    have hw : (s < t) ↔ (s < v.p.L) := by
      unfold Place.center at h ht
      constructor <;> intro k <;> by_contra! hh <;> exact h ⟨by linarith, by linarith⟩
    simp only [choose,hw,r,c,ite_self,he]
    linarith only [low,hl]

theorem lower {t : ℝ} (ht : v.p.center t) :
    (1/2)*v.gap t ≤ v.p.score t + v.loss := by
  have a := (v.p.switched v.chart t).1
  have b := (segInt v.p.L v.p.R).const_mul P.cent
  have c := v.fi.const_mul P.small
  have d := v.outI.const_mul P.tail
  have h := integral_mono_ae ((v.gapI t).const_mul (1/2)) (((a.add b).add c).add d)
    (v.lowerPoint ht)
  erw [integral_add ((a.add b).add c) d,integral_add (a.add b) c,integral_add a b] at h
  simp only [integral_const_mul, (v.p.switched v.chart t).2,segLen _ _ v.p.ordered] at h
  unfold loss width S outside gap
  linarith only [h]

theorem master {t : ℝ} (ht : v.p.center t) :
    (1/2)*v.gap t + v.p.gain t ≤ v.B := by
  unfold B
  linarith only [v.p.upper t,v.lower ht]

theorem gainBound {t : ℝ} (ht : v.p.center t) : v.p.gain t ≤ v.B := by
  linarith only [v.master ht,v.gap0 t]

theorem both : v.energy ≤ 4*(v.p.base+v.p.endCost+v.loss) := by
  have hL : v.gap v.p.L = ∫ s, v.gapC s := by
    unfold gap
    congr 1
    funext s
    by_cases h : s < v.p.L
    · have h0 := v.off s fun g => (not_le.mpr h) g.1
      simp [choose,h,h0]
    · simp [choose,h]
  have hR : v.gap v.p.R = ∫ s, v.gapR s := by
    unfold gap
    congr 1
    funext s
    rcases lt_trichotomy s v.p.R with h|h|h
    · simp [choose,h]
    · subst s; simp [choose,v.tip]
    · have h0 := v.off s fun g => (not_le.mpr h) g.2
      simp [choose,h.not_gt,h0]
  have h1 := v.lower (t := v.p.L) ⟨le_rfl,v.p.ordered⟩
  have h2 := v.lower (t := v.p.R) ⟨v.p.ordered,le_rfl⟩
  rw [hL] at h1
  rw [hR] at h2
  unfold energy
  linarith only [h1,h2,v.p.extreme v.p.L (Or.inl rfl),v.p.extreme v.p.R (Or.inr rfl)]

theorem doubles {ε : ℝ} (he : 0 < ε) :
    ε*v.D ≤ (ε*P.ρ+ε^2)*v.S + ε*v.pad + v.B :=
  v.p.doubleBound v.f v.Z v.fi v.fzi v.f0 v.f1 v.z1
    (fun s h => (v.off s h).2.2.1) v.pad0 P.hr v.diameter (fun _ => v.gainBound) he

end Site
end RichCircles.Cuts
end
