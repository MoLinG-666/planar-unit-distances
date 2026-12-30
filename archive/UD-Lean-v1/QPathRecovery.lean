module
public import QPathBits
public import QPathClip

@[expose] public section
noncomputable section
namespace RichCircles.Quant.Paths
open Cuts Walk Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge MeasureTheory Disc
open scoped Classical
set_option maxHeartbeats 850000
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
  (m : Reduction.Model G) (π : Partition Q) (v : Index m.K)
open ActualGrid

lemma bias_test (x y : P) (s : ℝ) :
    avg m.layout π v (bias x y) s =
      (patterns v m.layout.Z s).E (fun i => bit (i (.inl x) = i (.inl y))) + 1 -
      (patterns v m.layout.U (-s)).E (fun i => bit (i (.inl x) = i (.inl y))) := by
  simp only [avg,bias,Mass.sub,Mass.add,Mass.const,gridOne,mul_one]
  simp only [gridsAt,parE,Mass.const,patterns_one,mul_one]

lemma step_int (a : ℝ) : IntegrableOn (fun s => bit (s < a)) (fullWindow m.layout π v) := by
  have e : (fun s => bit (s < a)) = (Set.Iio a).indicator (fun _ => (1:ℝ)) := by
    ext s
    by_cases h : s < a <;> simp [bit,Set.indicator,h]
  rw [e]
  exact (integrableOn_const (finiteWindow m.layout π v)).indicator measurableSet_Iio

lemma small_int {f : ℝ → ℝ} {C : ℝ} (h : Integrable f ∧ (∫ s, |f s|) ≤ C)
    (S : Set ℝ) : |∫ s in S, f s| ≤ C :=
  abs_integral_le_integral_abs.trans ((setIntegral_le_integral h.1.abs
    (Filter.Eventually.of_forall fun _ => abs_nonneg _)).trans h.2)

lemma bias_close {x y : P} {j : Jump} {q : Q}
    (D : Dist v m.layout.Z m.layout.U (.inl x) (.inr q) (.inl y) j) :
    |A m π v (bias x y) -
      (Clipping.clamp (L m π v) (R m π v) j.u - L m π v +
       (Clipping.clamp (L m π v) (R m π v) j.d - L m π v))| ≤ arch 2.2 v := by
  let W := fullWindow m.layout π v
  let E := fun s => rr m v j.u s - bit (s<j.u)
  let F := fun s => cc m v j.d s - (1-bit (s<j.d))
  have he : Integrable E := (rerror m v j.u).1
  have hf : Integrable F := (cerror m v j.d).1
  have g : A m π v (bias x y) -
      ((∫ s in W, bit (s<j.u)) + (∫ s in W, bit (s<j.d))) =
      (∫ s in W, E s) - (∫ s in W, F s) := by
    unfold A
    erw [←integral_add (step_int m π v j.u) (step_int m π v j.d),
      ←integral_sub (avg_int m.layout π v (bias x y)) ((step_int m π v j.u).add (step_int m π v j.d)),
      ←integral_sub he.integrableOn hf.integrableOn]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (pair_laws m v D.zu D.wd)] with s hs
    simp only [Pi.add_apply]
    rw [bias_test,hs.1,hs.2]
    unfold E F
    ring
  have ha : arch 2.2 v = arch 1.1 v + arch 1.1 v := by cases v <;> norm_num [arch]
  have hw (a : ℝ) : (∫ s in W, bit (s<a)) =
      Clipping.clamp (L m π v) (R m π v) a - L m π v := by
    rw [show W = _ from window m π v,int_step (ordered m π v)]
  rw [←hw,←hw,g,ha]
  exact (abs_sub _ _).trans (add_le_add (small_int (rerror m v j.u) W) (small_int (cerror m v j.d) W))

lemma bias_diag (x : P) : A m π v (bias x x) = R m π v - L m π v := by
  have h : bias (Q := Q) x x = (fun _ _ => 1) := by
    funext t b
    simp [bias,bit]
  rw [h,A,window]
  simp only [avg,Mass.const,gridOne,mul_one,setIntegral_const,Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr (ordered m π v)),smul_eq_mul]

lemma bias_defect {x y : P} {q : Q} (hx : G.edge x q) (hy : G.edge y q) :
    |A m π v (bias x y) - (clipped m π (x,q) v + clipped m π (y,q) v)| ≤
      defectAt m π v (x,q) (y,q) + arch 2.2 v := by
  rw [clip_formula,clip_formula,defectAt]
  by_cases h : x = y
  · subst y
    rw [dite_eq_right (show ¬(m.layout.sampler π).distinct ((x,q),(x,q)) from fun h' => h' rfl),
      bias_diag]
    have hn : 0 ≤ arch 2.2 v := by cases v <;> norm_num [arch]
    apply le_trans _ (le_add_of_nonneg_right hn)
    exact le_of_eq (congrArg abs (by ring))
  have hn : (m.layout.sampler π).distinct ((x,q),(y,q)) := (not_congr (m.layout.sameP hx hy)).mpr h
  let j := (m.layout.sampler π).jump v ⟨((x,q),(y,q)),hn⟩
  rw [dite_eq_left hn,add_comm (Clipping.defect _ _ _)]
  have ha : j.a = (m.layout.sampler π).order v (x,q) := rfl
  have hb : j.b = (m.layout.sampler π).order v (y,q) := rfl
  let C := Clipping.clamp (L m π v) (R m π v)
  apply le_trans (abs_sub_le _ (C j.u-L m π v+(C j.d-L m π v)) _)
  refine add_le_add (bias_close m π v (Finish.SiteData.atQ m v hx hy hn)) ?_
  change _ ≤ |C j.u+C j.d-C j.a-C j.b|
  rw [ha,hb]
  unfold C
  exact le_of_eq (congrArg abs (by ring))

theorem recover_one {x y : P} {q : Q} (hx : G.edge x q) (hy : G.edge y q) :
    |clipped m π (x,q) v - clipped m π (y,q) v - A m π v (sg x q y)| ≤
      defectAt m π v (x,q) (y,q) + arch 2.2 v +
      2*(A m π v (badT (x,q)) + A m π v (badT (y,q))) := by
  have h := abs_le.mp (bias_defect m π v hx hy)
  have k := abs_le.mp (sg_integral m π v x q y)
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2,k.1,k.2]

end RichCircles.Quant.Paths
end
