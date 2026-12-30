module
public import QTestsSamples

/-! Two translations towards the median. Their images lie in
complementary halves of the original central interval. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Tests
open MeasureTheory Set
set_option maxHeartbeats 800000

lemma shifted {f g : ℝ → ℝ} {l r m d : ℝ}
    (hd : 0 < d) (hl : l ≤ m) (hr : m ≤ r)
    (hf : IntegrableOn f (Icc l r)) (hg : IntegrableOn g (Icc l r))
    (hn : ∀ x, 0 ≤ g x) (hu : ∀ x, f x ≤ 2)
    (left : ∀ s, s+d < m → f s ≤ g (s+d))
    (right : ∀ s, m ≤ s+ -d → f s ≤ g (s+ -d)) :
    (∫ s in Icc l r, f s) ≤ (∫ s in Icc l r, g s) + 4*d := by
  let w := Icc l r
  let a := Iio m
  let b := Icc (m-d) (m+d)
  let u := a.indicator (w.indicator g)
  let v := (aᶜ).indicator (w.indicator g)
  let z := b.indicator (fun _ => (2 : ℝ))
  have h : Integrable (w.indicator g) := hg.integrable_indicator measurableSet_Icc
  have iu : Integrable u := h.indicator measurableSet_Iio
  have iv : Integrable v := h.indicator measurableSet_Iio.compl
  have iz : Integrable z := (integrableOn_const (s:=b) (μ:=volume) (C:=(2:ℝ))
    (by unfold b; finiteness)).integrable_indicator measurableSet_Icc
  have ha := iu.comp_add_right d
  have hb := iv.comp_add_right (-d)
  have est : w.indicator f ≤ fun s => (u (s+d) + v (s+ -d)) + z s := by
    intro s
    have h₁ : 0 ≤ u (s+d) :=
      indicator_nonneg (fun _ _ => indicator_nonneg (fun x _ => hn x) _) _
    have h₂ : 0 ≤ v (s+ -d) :=
      indicator_nonneg (fun _ _ => indicator_nonneg (fun x _ => hn x) _) _
    have h₃ : 0 ≤ z s := indicator_nonneg (fun _ _ => by norm_num) _
    by_cases hs : s ∈ w
    · rw [indicator_of_mem hs]
      rcases lt_or_ge (s+d) m with L|L
      · have ht : s+d ∈ w := ⟨hs.1.trans (by linarith),L.le.trans hr⟩
        refine le_trans ?_ ((le_add_of_nonneg_right h₂).trans (le_add_of_nonneg_right h₃))
        rw [show u (s+d) = g (s+d) by
          rw [show u = a.indicator (w.indicator g) from rfl,
            indicator_of_mem (show s+d ∈ a from L),indicator_of_mem ht]]
        exact left s L
      rcases le_or_gt m (s+ -d) with R|R
      · have ht : s+ -d ∈ w := ⟨hl.trans R,le_trans (by linarith) hs.2⟩
        refine le_trans ?_ ((le_add_of_nonneg_left h₁).trans (le_add_of_nonneg_right h₃))
        rw [show v (s+ -d) = g (s+ -d) by
          rw [show v = (aᶜ).indicator (w.indicator g) from rfl,
            indicator_of_mem (show s+ -d ∈ aᶜ from not_lt.mpr R),indicator_of_mem ht]]
        exact right s R
      have ht : s ∈ b := ⟨by linarith,by linarith⟩
      exact (hu s).trans ((show 2 = z s from (indicator_of_mem ht (fun _ => (2:ℝ))).symm).le.trans
        (le_add_of_nonneg_left (add_nonneg h₁ h₂)))
    · rw [indicator_of_notMem hs]
      exact add_nonneg (add_nonneg h₁ h₂) h₃
  have e := integral_mono (hf.integrable_indicator measurableSet_Icc) ((ha.add hb).add iz) est
  erw [integral_indicator measurableSet_Icc,integral_add (ha.add hb) iz,integral_add ha hb,
    integral_add_right_eq_self,integral_add_right_eq_self] at e
  have eu : (∫ s, u s) + (∫ s, v s) = ∫ s in Icc l r, g s := by
    unfold u v a
    rw [integral_indicator measurableSet_Iio,integral_indicator measurableSet_Iio.compl,
      integral_add_compl measurableSet_Iio h,integral_indicator measurableSet_Icc]
  have ez : (∫ s, z s) = 4*d := by
    unfold z b
    rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,
      smul_eq_mul,max_eq_left (by linarith)]
    ring
  rwa [eu,ez] at e

end RichCircles.Quant.Tests
end
