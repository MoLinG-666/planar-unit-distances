module

public import RichCircles.GridPlace
public import RichCircles.Minority
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A direct end-strip estimate. One width for the whole place replaces
the layer-cake argument and avoids selecting maxima or individual peaks. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts
open MeasureTheory Set
variable {X : Type*}

lemma Mass.integrable (p : Mass X) (F : X → ℝ → ℝ) (h : ∀ i, Integrable (F i)) :
    Integrable (fun s => p.E fun i => F i s) :=
  integrable_finsetSum p.set (f := fun i s => p.w i * F i s) fun i _ => (h i).const_mul _

lemma Mass.integral (p : Mass X) (F : X → ℝ → ℝ) (h : ∀ i, Integrable (F i)) :
    (∫ s, p.E (fun i => F i s)) = p.E (fun i => ∫ s, F i s) := by
  unfold E
  rw [integral_finsetSum p.set (f := fun i s => p.w i * F i s)
    (fun i _ => (h i).const_mul _)]
  simp only [integral_const_mul]

def segment (a b : ℝ) := (Icc a b).indicator (fun _ => (1:ℝ))
lemma segIn {a b s : ℝ} (ha : a ≤ s) (hb : s ≤ b) : segment a b s = 1 :=
  indicator_of_mem (show s ∈ Icc a b from ⟨ha,hb⟩) _
lemma segPos (a b s : ℝ) : 0 ≤ segment a b s :=
  indicator_nonneg (fun _ _ => zero_le_one) _
lemma segInt (a b : ℝ) : Integrable (segment a b) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
lemma segLen (a b : ℝ) (h : a ≤ b) : (∫ s, segment a b s) = b-a := by
  rw [segment,integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,
    smul_eq_mul,mul_one,max_eq_left (sub_nonneg.mpr h)]

namespace Jump
variable (j : Jump)
def strips (H r s : ℝ) := segment (j.d-H) (j.d+r) s + segment (j.u-r) (j.u+H) s
def possible (H s : ℝ) := bit (j.d-H ≤ s ∧ s ≤ j.u+H)
lemma strips_nn (H r s : ℝ) : 0 ≤ j.strips H r s :=
  add_nonneg (segPos _ _ _) (segPos _ _ _)
lemma strips_int (H r : ℝ) : Integrable (j.strips H r) :=
  (segInt _ _).add (segInt _ _)
lemma strips_len {H r : ℝ} (h : 0 ≤ H) (hr : 0 ≤ r) :
    (∫ s, j.strips H r s) = 2*(H+r) := by
  unfold strips
  rw [integral_add (segInt _ _) (segInt _ _),segLen _ _ (by linarith),segLen _ _ (by linarith)]
  ring

lemma stripCover (H s : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    r*j.possible H s ≤ r*j.strips H r s + j.gain s := by
  have hn := j.strips_nn H r s
  have hg : 0 ≤ j.gain s := le_max_left _ _
  unfold possible
  by_cases h : j.d-H ≤ s ∧ s ≤ j.u+H
  · rw [bit_of h,mul_one]
    by_cases h1 : s ≤ j.d+r
    · unfold strips
      rw [segIn h.1 h1]
      nlinarith only [hg,mul_nonneg hr (segPos (j.u-r) (j.u+H) s)]
    by_cases h2 : j.u-r ≤ s
    · unfold strips
      rw [segIn h2 h.2]
      nlinarith only [hg,mul_nonneg hr (segPos (j.d-H) (j.d+r) s)]
    · have h3 : r ≤ j.gain s := le_max_of_le_right (le_min (by linarith) (by linarith))
      exact h3.trans (le_add_of_nonneg_left (mul_nonneg hr hn))
  · rw [bit_not h,mul_zero]
    exact add_nonneg (mul_nonneg hr hn) hg
end Jump

namespace Place
variable (p : Place X)
def bands (H r s : ℝ) := p.law.E fun i => (p.jump i).strips H r s

lemma bandInt (H r : ℝ) : Integrable (p.bands H r) :=
  p.law.integrable (fun i => (p.jump i).strips H r) fun i => (p.jump i).strips_int H r

lemma bandLen {H r : ℝ} (h : 0 ≤ H) (hr : 0 ≤ r) :
    (∫ s, p.bands H r s) ≤ 2*(H+r) := by
  unfold bands
  rw [p.law.integral (fun i => (p.jump i).strips H r) (fun i => (p.jump i).strips_int H r)]
  simp only [Jump.strips_len _ h hr,p.law.const]
  exact mul_le_of_le_one_right (by positivity) p.subprob

theorem stripPoint {s f Z H r ρ B : ℝ} (hr : 0 ≤ r) (hf : 0 ≤ f) (hf' : f ≤ 1/2)
    (hz : Z ≤ ρ + p.law.E (fun i => (p.jump i).possible H s)) (hb : p.gain s ≤ B) :
    r*(f*Z) ≤ (r*ρ+B)*f + (r/2)*p.bands H r s := by
  have h := p.law.mono (fun i => (p.jump i).stripCover H s hr)
  rw [p.law.mul,p.law.add,p.law.mul] at h
  have hn : 0 ≤ p.bands H r s := p.law.nn (fun i => (p.jump i).strips_nn H r s)
  have hk : r*Z ≤ r*ρ+B + r*p.bands H r s := by
    unfold gain at hb
    unfold bands
    linarith only [h,hb,mul_le_mul_of_nonneg_left hz hr]
  linarith only [mul_le_mul_of_nonneg_left hk hf,
    mul_le_mul_of_nonneg_left hf' (mul_nonneg hr hn)]

end Place
end RichCircles.Cuts
end
