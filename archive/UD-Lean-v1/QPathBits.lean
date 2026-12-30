module
public import QPathMean

@[expose] public section
noncomputable section
namespace RichCircles.Quant.Paths
open Cuts Walk Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge MeasureTheory Disc
open scoped Classical
set_option maxHeartbeats 850000
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
  (m : Reduction.Model G) (π : Partition Q) (v : Index m.K)
open ActualGrid
def bias (x y : P) : Test P Q := fun t _ =>
  bit (t.1 (.inl x) = t.1 (.inl y)) + 1 - bit (t.2 (.inl x) = t.2 (.inl y))
def labelT (e : P × Q) : Test P Q := fun _ b => bit (event b e)

lemma bit_cases (p : Prop) : bit p = 0 ∨ bit p = 1 := by
  by_cases h : p
  · exact .inr (bit_of h)
  exact .inl (bit_not h)

lemma of_zero {p : Prop} (h : bit p = 0) : ¬ p := by
  intro hp
  exact one_ne_zero ((bit_of hp).symm.trans h)

lemma of_one {p : Prop} (h : bit p = 1) : p := by
  by_contra hp
  exact zero_ne_one ((bit_not hp).symm.trans h)

omit [Fintype P] [Fintype Q] [Nonempty P] in
lemma sg_bound (x : P) (q : Q) (y : P) (t : Joint (P ⊕ Q)) (b : P × Q → Bool) :
    |sg x q y t b - (bias x y t b - 2*labelT (y,q) t b)| ≤
      2*(badT (x,q) t b + badT (y,q) t b) := by
  unfold sg phi bias labelT badT
  have h := recovery_bits (bit_cases (event b (x,q))) (bit_cases (event b (y,q)))
    (bit_cases (t.1 (.inl x) = t.1 (.inl y))) (bit_cases (t.2 (.inl x) = t.2 (.inl y)))
  by_cases hx : bad t.1 t.2 (event b) (x,q)
  · rw [bit_of hx]
    exact h.1.trans (by linarith only [bit_nn (bad t.1 t.2 (event b) (y,q))])
  by_cases hy : bad t.1 t.2 (event b) (y,q)
  · rw [bit_of hy]
    exact h.1.trans (by linarith only [bit_nn (bad t.1 t.2 (event b) (x,q))])
  rw [bit_not hx,bit_not hy,add_zero,mul_zero,abs_nonpos_iff, sub_eq_zero]
  obtain ⟨rx,cx⟩ := not_not.mp hx
  obtain ⟨ry,cy⟩ := not_not.mp hy
  apply h.2
  · intro he
    constructor
    · apply bit_not
      intro hr
      have hi : hit t.1 (x,q) ↔ hit t.1 (y,q) := by unfold hit; simp only [hr]
      exact he (congrArg bit (propext (rx.symm.trans (hi.trans ry))))
    · apply bit_not
      intro hc
      have hi : hit t.2 (x,q) ↔ hit t.2 (y,q) := by unfold hit; simp only [hc]
      have hk := cx.symm.trans (hi.trans cy)
      exact he (congrArg bit (propext (not_iff_not.mp hk)))
  · intro h₁ h₂
    exact bit_of ((cx.mpr (of_zero h₁)).trans (cy.mpr (of_zero h₂)).symm)
  · intro h₁ h₂
    exact bit_of ((rx.mpr (of_one h₁)).trans (ry.mpr (of_one h₂)).symm)

lemma labelT_clipped (e : P × Q) : A m π v (labelT e) = clipped m π e v := by
  simp only [A,avg,labelT,bit_event,Mass.const,gridOne,mul_one]
  rfl

lemma sg_integral (x : P) (q : Q) (y : P) :
    |A m π v (sg x q y) - (A m π v (bias x y) - 2*clipped m π (y,q) v)| ≤
      2*(A m π v (badT (x,q)) + A m π v (badT (y,q))) := by
  have h := (A_abs m π v (fun t b => sg x q y t b - (bias x y t b - 2*labelT (y,q) t b))).trans
    (A_mono m π v (sg_bound x q y))
  rwa [A_sub,A_sub,A_mul,labelT_clipped,A_mul,A_add] at h

lemma int_step {a b : ℝ} (h : a ≤ b) (x : ℝ) :
    (∫ s in Set.Icc a b, bit (s<x)) = Clipping.clamp a b x - a := by
  rw [← integral_indicator measurableSet_Icc,Clipping.clamp,add_sub_cancel_right,
    ← (stepIntegral (min b x) (min a x)).2]
  apply integral_congr_ae
  filter_upwards [avoid b] with s hs
  simp only [delta,lt_min_iff]
  rcases lt_or_ge s a with ha|ha
  · rw [Set.indicator_of_notMem (show s ∉ Set.Icc a b from fun h' => ha.not_ge h'.1)]
    simp only [ha,ha.trans_le h,true_and,sub_self]
  rcases lt_or_ge s b with hb|hb
  · rw [Set.indicator_of_mem (show s ∈ Set.Icc a b from ⟨ha,hb.le⟩)]
    simp only [hb,true_and,ha.not_gt,false_and,bit_not (not_false),sub_zero]
  rw [Set.indicator_of_notMem (show s ∉ Set.Icc a b from fun h' => hs (h'.2.antisymm hb))]
  simp only [hb.not_gt,ha.not_gt,false_and,sub_self]

lemma clip_formula (e : P × Q) :
    clipped m π e v = Clipping.clamp (L m π v) (R m π v) ((m.layout.sampler π).order v e) - L m π v := by
  rw [clipped, window, int_step (ordered m π v)]

end RichCircles.Quant.Paths
end
