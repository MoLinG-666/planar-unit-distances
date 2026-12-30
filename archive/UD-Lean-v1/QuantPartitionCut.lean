/-
Adapted from OpenAI, openai/math, lean/OAI/Geometry/UnitDistances/Cutting.lean,
tree at https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15
Apache License 2.0 (see QuantPartition-LICENSE.txt).
Changes: limited imports and prerequisite declarations, split into modules,
removed unrelated results and ported to Lean 4.37.1.
-/
module
public import Mathlib.Geometry.Euclidean.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Push

@[expose] public section
namespace OAI

namespace PlanarUnitDistances.CircleCutting
open Set Polynomial

abbrev Plane := EuclideanSpace ℝ (Fin 2)

lemma plane_dist_sq (p q : Plane) :
    dist p q ^ 2 = (p 0-q 0)^2+(p 1-q 1)^2 := by
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp only [WithLp.ofLp_sub,Pi.sub_apply,Real.norm_eq_abs,sq_abs]

lemma finite_circle_intersection (c d : Plane) (hcd : c ≠ d) :
    {p : Plane | dist p c = 1 ∧ dist p d = 1}.Finite := by
  let S : Set Plane := {p | dist p c = 1 ∧ dist p d = 1}
  by_cases hs : S.Subsingleton
  · exact hs.finite
  obtain ⟨a,ha,b,hb,hab⟩ := Set.not_subsingleton_iff.mp hs
  apply (Set.toFinite ({a,b} : Set Plane)).subset
  intro p hp
  apply Set.mem_insert_iff.mpr
  have h := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    (by simp : Module.finrank ℝ Plane = 2) hcd hab ha.1 hb.1 hp.1 ha.2 hb.2 hp.2
  exact h.imp_right (fun h => Set.mem_singleton_iff.mpr h)

noncomputable def circleIntersections (Q : Finset Plane) : Finset Plane := by
  classical
  exact ((Q ×ˢ Q).biUnion fun cd => if h : cd.1 = cd.2 then ∅ else
    (finite_circle_intersection cd.1 cd.2 h).toFinset)

lemma mem_circleIntersections {Q : Finset Plane} {c d p : Plane}
    (hc : c ∈ Q) (hd : d ∈ Q) (hcd : c ≠ d)
    (hpc : dist p c = 1) (hpd : dist p d = 1) : p ∈ circleIntersections Q := by
  classical
  apply Finset.mem_biUnion.mpr
  refine ⟨(c,d),Finset.mem_product.mpr ⟨hc,hd⟩,?_⟩
  simp only [dite_eq_right hcd,Set.Finite.mem_toFinset,mem_ofPred_eq]
  exact ⟨hpc,hpd⟩

noncomputable def direction (t : ℝ) : Plane :=
  WithLp.toLp 2 ![(1-t^2)/(1+t^2), 2*t/(1+t^2)]

lemma direction_unit (t : ℝ) : (direction t 0)^2+(direction t 1)^2 = 1 := by
  have ht : 1+t^2 ≠ 0 := by nlinarith [sq_nonneg t]
  simp only [direction,WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  field_simp
  ring

noncomputable def projection (e p : Plane) : ℝ := e 0*p 0+e 1*p 1

noncomputable def directionPolynomial (a b c : ℝ) : Polynomial ℝ :=
  C a*(1-X^2)+C b*(2*X)-C c*(1+X^2)

lemma directionPolynomial_ne_zero {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    directionPolynomial a b c ≠ 0 := by
  intro hz
  have h0 := congrArg (fun p : Polynomial ℝ => p.coeff 0) hz
  have h1 := congrArg (fun p : Polynomial ℝ => p.coeff 1) hz
  have h2 := congrArg (fun p : Polynomial ℝ => p.coeff 2) hz
  norm_num [directionPolynomial, coeff_one, coeff_X] at h0 h1 h2
  rcases h with h | h | h <;> apply h <;> linarith

lemma directionPolynomial_eval (a b c t : ℝ) :
    (directionPolynomial a b c).eval t =
      (direction t 0*a+direction t 1*b-c)*(1+t^2) := by
  have ht : 1+t^2 ≠ 0 := by nlinarith [sq_nonneg t]
  simp only [directionPolynomial,eval_sub,eval_add,eval_mul,eval_C,eval_one,eval_pow,
    eval_X,Polynomial.eval_ofNat,direction,WithLp.ofLp_toLp,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one]
  field_simp

lemma avoids_finite_polynomials {ι : Type*} [Finite ι]
    (f : ι → Polynomial ℝ) (hf : ∀ i, f i ≠ 0) :
    ∃ t : ℝ, ∀ i, (f i).eval t ≠ 0 := by
  classical
  let := Fintype.ofFinite ι
  let F := ∏ i, f i
  have hF : F ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hf i)
  have he : ∃ t, F.eval t ≠ 0 := by
    by_contra h
    push Not at h
    exact hF (Polynomial.zero_of_eval_zero F h)
  obtain ⟨t,ht⟩ := he
  refine ⟨t,fun i hi => ht ?_⟩
  simp only [F,eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

theorem exists_good_direction (A P Q : Finset Plane) :
    ∃ e : Plane, (e 0)^2+(e 1)^2 = 1 ∧
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → projection e a ≠ projection e b) ∧
      (∀ p ∈ P, ∀ c ∈ Q, projection e (p-c) ≠ 1 ∧ projection e (p-c) ≠ -1) := by
  classical
  let I := {ab : A × A // ab.1 ≠ ab.2}
  let J := P × Q × Bool
  let f : I ⊕ J → Polynomial ℝ := fun k => match k with
    | .inl ab => directionPolynomial ((ab.val.1 : Plane) 0-(ab.val.2 : Plane) 0)
        ((ab.val.1 : Plane) 1-(ab.val.2 : Plane) 1) 0
    | .inr pc => directionPolynomial ((pc.1 : Plane) 0-(pc.2.1 : Plane) 0)
        ((pc.1 : Plane) 1-(pc.2.1 : Plane) 1) (if pc.2.2 then 1 else -1)
  have hf : ∀ k, f k ≠ 0 := by
    intro k
    cases k with
    | inl ab =>
      apply directionPolynomial_ne_zero
      by_contra h
      push Not at h
      apply ab.property
      apply Subtype.ext
      ext i
      fin_cases i
      · exact sub_eq_zero.mp h.1
      · exact sub_eq_zero.mp h.2.1
    | inr pc =>
      apply directionPolynomial_ne_zero
      right; right
      split <;> norm_num
  obtain ⟨t,ht⟩ := avoids_finite_polynomials f hf
  refine ⟨direction t,direction_unit t,?_,?_⟩
  · intro a ha b hb hab heq
    have hne := ht (.inl ⟨(⟨a,ha⟩,⟨b,hb⟩),by intro h; exact hab (congrArg Subtype.val h)⟩)
    apply hne
    rw [show f (.inl ⟨(⟨a,ha⟩,⟨b,hb⟩),_⟩) = directionPolynomial (a 0-b 0) (a 1-b 1) 0 from rfl,
      directionPolynomial_eval]
    unfold projection at heq
    have hz : direction t 0*(a 0-b 0)+direction t 1*(a 1-b 1)-0 = 0 := by linarith
    rw [hz,zero_mul]
  · intro p hp c hc
    constructor
    · intro heq
      have hne := ht (.inr (⟨p,hp⟩,⟨c,hc⟩,true))
      apply hne
      change (directionPolynomial (p 0-c 0) (p 1-c 1) 1).eval t = 0
      rw [directionPolynomial_eval]
      change direction t 0*(p 0-c 0)+direction t 1*(p 1-c 1) = 1 at heq
      rw [heq,sub_self,zero_mul]
    · intro heq
      have hne := ht (.inr (⟨p,hp⟩,⟨c,hc⟩,false))
      apply hne
      change (directionPolynomial (p 0-c 0) (p 1-c 1) (-1)).eval t = 0
      rw [directionPolynomial_eval]
      change direction t 0*(p 0-c 0)+direction t 1*(p 1-c 1) = -1 at heq
      rw [heq,sub_self,zero_mul]

noncomputable def rotate (e p : Plane) : Plane :=
  WithLp.toLp 2 ![projection e p,-e 1*p 0+e 0*p 1]

lemma rotate_dist (e : Plane) (he : (e 0)^2+(e 1)^2=1) (p q : Plane) :
    dist (rotate e p) (rotate e q) = dist p q := by
  apply (sq_eq_sq₀ (dist_nonneg) (dist_nonneg)).mp
  rw [plane_dist_sq,plane_dist_sq]
  simp only [rotate,projection,WithLp.ofLp_toLp,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one]
  nlinarith [sq_nonneg (p 0-q 0),sq_nonneg (p 1-q 1)]

lemma continuous_rotate (e : Plane) : Continuous (rotate e) := by
  unfold rotate projection
  fun_prop

lemma rotate_injective (e : Plane) (he : (e 0)^2+(e 1)^2=1) :
    Function.Injective (rotate e) := by
  intro p q h
  apply dist_eq_zero.mp
  rw [← rotate_dist e he,h,dist_self]

lemma circle_intersection_card (c d : Plane) (hcd : c ≠ d) (S : Finset Plane)
    (hS : ∀ p ∈ S, dist p c=1 ∧ dist p d=1) : S.card ≤ 2 := by
  classical
  by_cases hs : (S : Set Plane).Subsingleton
  · exact (Finset.card_le_one.mpr (fun a ha b hb => hs ha hb)).trans (by decide)
  obtain ⟨a,ha,b,hb,hab⟩ := Set.not_subsingleton_iff.mp hs
  apply (Finset.card_le_card (show S ⊆ {a,b} from ?_)).trans Finset.card_le_two
  intro p hp
  have h := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    (by simp : Module.finrank ℝ Plane = 2) hcd hab
    (hS a ha).1 (hS b hb).1 (hS p hp).1
    (hS a ha).2 (hS b hb).2 (hS p hp).2
  simpa only [Finset.mem_insert,Finset.mem_singleton] using h

lemma circleIntersections_card (Q : Finset Plane) :
    (circleIntersections Q).card ≤ 2*Q.card^2 := by
  classical
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_sum (fun cd _ => show
      (if h : cd.1=cd.2 then ∅ else (finite_circle_intersection cd.1 cd.2 h).toFinset).card ≤ 2 from ?_)).trans
  · simp [Finset.card_product,pow_two,mul_comm]
  · split
    · simp
    · apply circle_intersection_card
      · assumption
      · intro p hp
        simpa only [Set.Finite.mem_toFinset,mem_ofPred_eq] using hp

noncomputable def branch (c : Plane) (upper : Bool) (x : ℝ) : ℝ :=
  c 1 + if upper then Real.sqrt (1-(x-c 0)^2) else -Real.sqrt (1-(x-c 0)^2)

def active (c : Plane) (x : ℝ) : Prop := c 0-1 < x ∧ x < c 0+1

lemma active_radicand {c : Plane} {x : ℝ} (h : active c x) :
    0 < 1-(x-c 0)^2 := by
  unfold active at h
  nlinarith

lemma closed_radicand {c : Plane} {x : ℝ} (h : c 0-1 ≤ x ∧ x ≤ c 0+1) :
    0 ≤ 1-(x-c 0)^2 := by
  nlinarith

lemma continuous_branch (c : Plane) (b : Bool) : Continuous (branch c b) := by
  cases b <;> unfold branch <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

lemma branch_order {c : Plane} {x : ℝ} (h : active c x) :
    branch c false x < branch c true x := by
  have hs := Real.sqrt_pos.mpr (active_radicand h)
  simp only [branch,Bool.false_eq_true,ite_false,ite_true]
  linarith

noncomputable def graphPoint (c : Plane) (b : Bool) (x : ℝ) : Plane :=
  WithLp.toLp 2 ![x,branch c b x]

lemma graphPoint_unit {c : Plane} {x : ℝ} (b : Bool)
    (h : c 0-1 ≤ x ∧ x ≤ c 0+1) : dist (graphPoint c b x) c = 1 := by
  have hs := Real.sq_sqrt (closed_radicand h)
  have hd := plane_dist_sq (graphPoint c b x) c
  apply (sq_eq_sq₀ dist_nonneg (by positivity : (0:ℝ) ≤ 1)).mp
  rw [hd]
  cases b <;> simp only [graphPoint,branch,WithLp.ofLp_toLp,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one,Bool.false_eq_true,ite_false,ite_true]
  all_goals nlinarith

lemma unit_iff_graph {c p : Plane} (h : active c (p 0)) :
    dist p c = 1 ↔ ∃ b : Bool, p 1=branch c b (p 0) := by
  constructor
  · intro hp
    have hd := plane_dist_sq p c
    have hs := Real.sq_sqrt (le_of_lt (active_radicand h))
    rw [hp] at hd
    have he : (p 1-c 1)^2 = (Real.sqrt (1-(p 0-c 0)^2))^2 := by nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hg | hg
    · refine ⟨true,?_⟩
      simp only [branch,ite_true]; linarith
    · refine ⟨false,?_⟩
      simp only [branch,Bool.false_eq_true,ite_false]; linarith
  · rintro ⟨b,hb⟩
    have hp : p = graphPoint c b (p 0) := by
      ext i
      fin_cases i
      · rfl
      · exact hb
    rw [hp]
    exact graphPoint_unit b ⟨le_of_lt h.1,le_of_lt h.2⟩

lemma unit_projection_closed {c p : Plane} (h : dist p c=1) :
    c 0-1 ≤ p 0 ∧ p 0 ≤ c 0+1 := by
  have hd := plane_dist_sq p c
  rw [h] at hd
  constructor <;> nlinarith [sq_nonneg (p 1-c 1)]

lemma active_of_unit_nonextreme {c p : Plane} (h : dist p c=1)
    (hlo : p 0 ≠ c 0-1) (hhi : p 0 ≠ c 0+1) : active c (p 0) :=
  ⟨lt_of_le_of_ne (unit_projection_closed h).1 (Ne.symm hlo),
    lt_of_le_of_ne (unit_projection_closed h).2 hhi⟩

noncomputable def eventAbscissas (Q : Finset Plane) : Finset ℝ :=
  (Q.biUnion fun c => {c 0-1,c 0+1}) ∪ (circleIntersections Q).image (· 0)

lemma extrema_mem_events {Q : Finset Plane} {c : Plane} (hc : c ∈ Q) :
    c 0-1 ∈ eventAbscissas Q ∧ c 0+1 ∈ eventAbscissas Q := by
  classical
  constructor <;> apply Finset.mem_union_left <;>
    apply Finset.mem_biUnion.mpr <;> refine ⟨c,hc,?_⟩ <;> simp

lemma branch_collision_event {Q : Finset Plane} {c d : Plane}
    (hc : c ∈ Q) (hd : d ∈ Q) {b b' : Bool} {x : ℝ}
    (hx : active c x) (hx' : active d x)
    (hne : (c,b) ≠ (d,b')) (he : branch c b x=branch d b' x) :
    x ∈ eventAbscissas Q := by
  classical
  have hcd : c ≠ d := by
    rintro rfl
    have hbb : b ≠ b' := fun h => hne (by rw [h])
    cases b <;> cases b' <;> simp only [ne_eq,not_true_eq_false] at hbb
    · exact (ne_of_lt (branch_order hx)) he
    · exact (ne_of_gt (branch_order hx)) he
  have hp : graphPoint c b x=graphPoint d b' x := by
    ext i
    fin_cases i
    · rfl
    · exact he
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  refine ⟨graphPoint c b x,?_,rfl⟩
  apply mem_circleIntersections hc hd hcd (graphPoint_unit b ⟨hx.1.le,hx.2.le⟩)
  rw [hp]
  exact graphPoint_unit b' ⟨hx'.1.le,hx'.2.le⟩

lemma same_side_of_not_mem {S : Set ℝ} (hS : S.OrdConnected)
    {a x y : ℝ} (ha : a ∉ S) (hx : x ∈ S) (hy : y ∈ S) :
    (a < x ↔ a < y) ∧ (x < a ↔ y < a) := by
  constructor <;> constructor <;> intro h
  · by_contra hn
    exact ha (hS.out hy hx ⟨le_of_not_gt hn,h.le⟩)
  · by_contra hn
    exact ha (hS.out hx hy ⟨le_of_not_gt hn,h.le⟩)
  · by_contra hn
    exact ha (hS.out hx hy ⟨h.le,le_of_not_gt hn⟩)
  · by_contra hn
    exact ha (hS.out hy hx ⟨h.le,le_of_not_gt hn⟩)

lemma active_constant {Q : Finset Plane} {S : Set ℝ} (hS : S.OrdConnected)
    (hE : ∀ x ∈ S, x ∉ eventAbscissas Q) {c : Plane} (hc : c ∈ Q)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : active c x ↔ active c y := by
  have hlo : c 0-1 ∉ S := fun h => hE _ h (extrema_mem_events hc).1
  have hhi : c 0+1 ∉ S := fun h => hE _ h (extrema_mem_events hc).2
  exact and_congr (same_side_of_not_mem hS hlo hx hy).1
    (same_side_of_not_mem hS hhi hx hy).2

lemma order_constant {S : Set ℝ} (hS : S.OrdConnected) {f g : ℝ → ℝ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hne : ∀ x ∈ S, f x ≠ g x) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : f x < g x) : f y < g y := by
  by_contra hn
  obtain ⟨z,hz,he⟩ := hS.isPreconnected.intermediate_value hx hy (hf.sub hg)
    (show (0:ℝ) ∈ Set.Icc (f x-g x) (f y-g y) from ⟨sub_nonpos.mpr hxy.le,
      sub_nonneg.mpr (le_of_not_gt hn)⟩)
  exact hne z hz (sub_eq_zero.mp he)

end PlanarUnitDistances.CircleCutting

end OAI
