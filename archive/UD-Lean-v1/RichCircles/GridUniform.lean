module

public import RichCircles.GridInputs

/-! The final quantifier order, and a separate comparison for real cuts
outside the windows. The latter pays only for paths with an atypical edge. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts
open Filter Topology MeasureTheory
variable {X V : Type*}

namespace Series
variable (s : Series)

/-- For each tolerance the index is chosen before the vector of cuts. -/
theorem uniformLittleO (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : s.V n → ℝ, (∀ v, ((s.a n).atV v).p.center (t v)) →
      (1/2)*(s.a n).weight.E (fun v => ((s.a n).atV v).gap (t v)) +
      (s.a n).weight.E (fun v => ((s.a n).atV v).p.gain (t v)) ≤ ε*s.S n := by
  obtain ⟨e,he0,h⟩ := s.uniform
  have hh : Tendsto (fun n => e n + (s.C+e n)/s.S n) atTop (𝓝 0) := by
    simpa only [zero_add] using he0.add ((he0.const_add s.C).div_atTop s.growth)
  filter_upwards [hh.eventually_lt_const he,s.growth.eventually_gt_atTop 0] with n hn hs
  intro t ht
  apply (h n t ht).trans
  rw [← lt_sub_iff_add_lt'] at hn
  linarith only [(div_lt_iff₀ hs).mp hn]
end Series

lemma tentLip (u d t y : ℝ) : tent u d t ≤ tent u d y + |t-y| := by
  unfold tent
  have h := abs_nonneg (t-y)
  have a := le_abs_self (t-y)
  have b := neg_abs_le (t-y)
  apply max_le
  · exact add_nonneg (le_max_left _ _) h
  · apply le_trans _ (add_le_add_left (le_max_right 0 (min (y-d) (u-y))) |t-y|)
    rw [← min_add_add_right]
    exact le_min (by linarith only [a,min_le_left (t-d) (u-t)])
      (by linarith only [b,min_le_right (t-d) (u-t)])

namespace Place
variable (p : Place X)
def project (t : ℝ) := max p.L (min p.R t)
lemma projIn (t : ℝ) : p.center (p.project t) :=
  ⟨le_max_left _ _,max_le p.ordered (min_le_left _ _)⟩

lemma typical (hw : 0 ≤ p.k.width) (t : ℝ) (i : X)
    (h : p.L+p.k.width ≤ (p.jump i).a ∧ p.L+p.k.width ≤ (p.jump i).b ∧
         (p.jump i).a+p.k.width ≤ p.R ∧ (p.jump i).b+p.k.width ≤ p.R) :
    (p.jump i).gain t ≤ (p.jump i).gain (p.project t) := by
  have eq := (p.jump i).balance
  unfold Jump.gain tent project
  rcases le_total t p.L with a|a
  · rw [max_eq_left ((min_le_right _ _).trans a)]
    apply max_le_max le_rfl
    apply le_min
    · linarith only [a,min_le_left (t-(p.jump i).d) ((p.jump i).u-t)]
    · linarith only [a,h,hw,eq,min_le_left (t-(p.jump i).d) ((p.jump i).u-t)]
  rcases le_total p.R t with b|b
  · rw [min_eq_left b,max_eq_right p.ordered]
    apply max_le_max le_rfl
    apply le_min
    · linarith only [b,h,hw,eq,min_le_right (t-(p.jump i).d) ((p.jump i).u-t)]
    · linarith only [b,min_le_right (t-(p.jump i).d) ((p.jump i).u-t)]
  · rw [min_eq_right b,max_eq_right a]

lemma projectBound (hw : 0 ≤ p.k.width) (t : ℝ) :
    p.gain t ≤ p.gain (p.project t) + |t-p.project t| * p.law.E p.bad := by
  unfold gain
  rw [← Mass.mul,← Mass.add]
  apply p.law.mono
  intro i
  unfold bad
  by_cases h : p.L+p.k.width ≤ (p.jump i).a ∧ p.L+p.k.width ≤ (p.jump i).b ∧
        (p.jump i).a+p.k.width ≤ p.R ∧ (p.jump i).b+p.k.width ≤ p.R
  · rw [bit_not (not_not.mpr h),mul_zero,add_zero]
    exact p.typical hw t i h
  · rw [bit_of h,mul_one]
    exact tentLip _ _ _ _
end Place

lemma Site.projectGap {P : Params} (v : Site P X) (t : ℝ) :
    v.gap t = v.gap (v.p.project t) := by
  unfold gap
  congr 1
  funext s
  by_cases h : v.p.center s
  · rcases h.2.eq_or_lt with k|k
    · subst s; simp [choose,v.tip]
    · have eq : s < v.p.project t ↔ s < t := by
        simp [Place.project,lt_max_iff,lt_min_iff,k,not_lt.mpr h.1]
      simp only [choose,eq]
  · have hh := v.off s h
    simp [choose,hh]

theorem Window.badMass {P : Params} {v : Site P X} {b : ℝ} (w : Window v b) :
    v.p.law.E v.p.bad ≤ 4*P.τ := by
  have h (i) : v.p.bad i ≤ bit (atypical v (v.p.jump i).a) +
      bit (atypical v (v.p.jump i).b) := by
    by_cases ha : atypical v (v.p.jump i).a
    · rw [bit_of ha]; exact (bit_le _).trans (le_add_of_nonneg_right (bit_nn _))
    by_cases hb : atypical v (v.p.jump i).b
    · rw [bit_of hb]; exact (bit_le _).trans (le_add_of_nonneg_left (bit_nn _))
    have ea := not_not.mp ha
    have eb := not_not.mp hb
    unfold Place.bad
    rw [bit_not (not_not.mpr ⟨ea.1,eb.1,ea.2,eb.2⟩)]
    exact add_nonneg (bit_nn _) (bit_nn _)
  have hh := v.p.law.mono h
  rw [Mass.add] at hh
  linarith only [hh,w.first,w.second,w.rare]

/-- For unrestricted cuts the original energy and tents are used. A
distance penalty vanishes identically on the admissible windows. -/
theorem Budget.realCuts {a : System V X} {C : ℝ} (w : Budget a C)
    (hw : ∀ v, 0 ≤ (a.atV v).p.k.width) (t : V → ℝ) :
    (1/2)*a.weight.E (fun v => (a.atV v).gap (t v)) +
    a.weight.E (fun v => (a.atV v).p.gain (t v)) ≤
      C + error C a.par.τ a.par.η * (a.S+1) +
        4*a.par.τ * a.weight.E (fun v => |t v - (a.atV v).p.project (t v)|) := by
  let r := fun v => (a.atV v).p.project (t v)
  have h := w.uniform r (fun v => (a.atV v).p.projIn _)
  have he (v) : (a.atV v).p.gain (t v) ≤ (a.atV v).p.gain (r v) +
      4*a.par.τ * |t v - r v| := by
    apply ((a.atV v).p.projectBound (hw v) (t v)).trans
    rw [mul_comm (4*a.par.τ)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (w.window v).badMass (abs_nonneg _)) _
  have g := a.weight.mono he
  rw [Mass.add,Mass.mul] at g
  have eq : a.weight.E (fun v => (a.atV v).gap (t v)) =
      a.weight.E (fun v => (a.atV v).gap (r v)) := a.weight.cong fun v => (a.atV v).projectGap _
  rw [eq]
  change _ ≤ _ + 4*a.par.τ * a.weight.E (fun v => |t v - r v|)
  linarith only [g,h]
end RichCircles.Cuts
end
