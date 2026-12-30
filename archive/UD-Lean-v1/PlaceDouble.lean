module
public import PlaceRules

/-! Outer double agreement, including the repeated paths. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open Real MeasureTheory Set Filter Squares NumberField
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]

def both (v : Index K) (j : Jump) (s : ℝ) : ℝ :=
  match v with
  | .inl _ => R j.u s * Squares.W j.d s
  | .inr _ => j.possible 0 s

lemma complexBoth {V : Type*} {v : InfinitePlace K} {z w : V → K} {x q y : V} {j : Jump}
    (D : Dist (.inl v) z w x q y j) (s : ℝ) :
    (frames.prod frames).real {p | hits (v.embedding ∘ z) s x y p.1 ∧
      hits (v.embedding ∘ w) (-s) x y p.2} = both (.inl v) j s := by
  rw [show {p : Frame × Frame | hits (v.embedding ∘ z) s x y p.1 ∧
        hits (v.embedding ∘ w) (-s) x y p.2} =
      {ω | hits (v.embedding ∘ z) s x y ω} ×ˢ {ν | hits (v.embedding ∘ w) (-s) x y ν}
        from rfl,measureReal_prod_prod]
  change probability _ _ _ _ * probability _ _ _ _ = _
  rw [rowEq _ D.embedded.zu,colEq _ D.embedded.wd]; rfl

lemma anti {Z : Frame → ℝ} (hm : Measurable Z) (a : ℝ) : Antitone (avgStep Z a) := by
  intro s t h
  exact integral_mono (stepInt hm a t) (stepInt hm a s)
    fun _ => bitMono (fun ht => lt_of_le_of_lt h ht)

lemma bothMeas (v : Index K) (j : Jump) : Measurable (both v j) := by
  cases v with
  | inl v =>
    exact (anti measX j.u).measurable.mul
      (measurable_const.sub (anti measX.neg j.d).measurable)
  | inr v =>
    exact Measurable.ite (measurableSet_Icc (a := j.d-0) (b := j.u+0))
      measurable_const measurable_const

lemma bothRange (v : Index K) (j : Jump) (s : ℝ) :
    0 ≤ both v j s ∧ both v j s ≤ 1 := by
  cases v with
  | inr _ => exact ⟨bit_nn _,bit_le _⟩
  | inl _ =>
    have hr := stepBounds _ measX j.u s
    have hc := stepBounds _ measX.neg j.d s
    exact ⟨mul_nonneg hr.1 (sub_nonneg.mpr hc.2),
      (mul_le_of_le_one_right hr.1 (sub_le_self _ hc.1)).trans hr.2⟩

theorem bothBound (v : Index K) (j : Jump) (s : ℝ) :
    both v j s ≤ j.possible (arch cutoff v) s := by
  by_cases h : j.d - arch cutoff v ≤ s ∧ s ≤ j.u + arch cutoff v
  · rw [Jump.possible,bit_of h]; exact (bothRange v j s).2
  rw [Jump.possible,bit_not h]
  cases v with
  | inr _ => exact (bit_not h).le
  | inl v =>
    change ¬(j.d-cutoff ≤ s ∧ s ≤ j.u+cutoff) at h
    change R j.u s * Squares.W j.d s ≤ 0
    rcases not_and_or.mp h with hl|hr
    · have e : avgStep (fun ω => -X ω) j.d s = 1 := by
        have ha : (fun ω => bit (s < j.d + -X ω)) =ᵐ[frames] (fun _ => (1:ℝ)) := by
          filter_upwards [upper] with ω hh
          exact bit_of (by change X ω ≤ cutoff at hh; linarith only [hh,hl])
        rw [avgStep,integral_congr_ae ha,integral_const,probReal_univ,one_smul]
      rw [Squares.W,e,sub_self,mul_zero]
    · have e : R j.u s = 0 := by
        have ha : (fun ω => bit (s < j.u + X ω)) =ᵐ[frames] (fun _ => (0:ℝ)) := by
          filter_upwards [upper] with ω hh
          exact bit_not (by change X ω ≤ cutoff at hh; linarith only [hh,hr])
        rw [R,avgStep,integral_congr_ae ha,integral_zero]
      rw [e,zero_mul]

namespace Sampler
variable {I E : Type*} [Fintype E] (B : Sampler K I E)

def repeats := 1-B.paths.total
def dual (v : Index K) (s : ℝ) := B.repeats + B.paths.E (fun i => both v (B.jump v i) s)

lemma dualRange (v : Index K) (s : ℝ) : 0 ≤ B.dual v s ∧ B.dual v s ≤ 1 := by
  refine ⟨add_nonneg (sub_nonneg.mpr B.subprob) (B.paths.nn fun _ => (bothRange _ _ _).1),?_⟩
  unfold dual repeats
  have h := B.paths.mono (g := fun _ => 1) (fun i => (bothRange v (B.jump v i) s).2)
  exact (add_le_add_right h _).trans_eq (sub_add_cancel _ _)

lemma dualMeas (v : Index K) : Measurable (B.dual v) := by
  exact measurable_const.add (Finset.measurable_fun_sum _ (fun i _ =>
    measurable_const.mul (bothMeas v (B.jump v i))))

theorem dualBound {ρ : ℝ} (h : B.repeats ≤ ρ) (v : Index K) (s : ℝ) :
    B.dual v s ≤ ρ + B.paths.E (fun i => (B.jump v i).possible (arch cutoff v) s) :=
  add_le_add h (B.paths.mono fun _ => bothBound _ _ _)
end Sampler
end RichCircles.Cuts.Arithmetic
end
