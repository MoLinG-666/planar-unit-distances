module
public import QuantNumBase
public import PlaceRules

@[expose] public section
noncomputable section
namespace RichCircles.Quant
set_option maxHeartbeats 800000

open Cuts Cuts.Arithmetic MeasureTheory

/-! ## The clipped defect and the two cuts on one path

Taking the sum of the two existing switch scores gives the window test
and twice the appropriate majority score on each tail. Their common
base term vanishes after summing over places. The opposite shifts must
be coupled here to retain the coefficient four in the absolute cost.
-/

namespace Clipping

def clamp (L R x : ℝ) := min R x - min L x + L

lemma clamp_eq {L R : ℝ} (h : L ≤ R) (x : ℝ) :
    clamp L R x = min R (max L x) := by
  unfold clamp
  rcases le_total x L with a|a
  · rw [max_eq_left a,min_eq_right h,min_eq_right a,min_eq_right (a.trans h)]
    ring
  · rw [max_eq_right a,min_eq_left a]
    ring

def defect (j : Jump) (L R : ℝ) :=
  |clamp L R j.u + clamp L R j.d - clamp L R j.a - clamp L R j.b|

def raw (j : Jump) (t : ℝ) :=
  min t j.u + min t j.d - min t j.a - min t j.b

lemma defect_eq (j : Jump) (L R : ℝ) : defect j L R = |raw j R - raw j L| := by
  unfold defect clamp raw
  congr 1
  ring

lemma bound_raw (j : Jump) (t : ℝ) : raw j t ≤ j.c := by
  unfold raw
  have hg : 0 ≤ tent j.u j.d t := le_max_left _ _
  linarith only [hg,idealSwitch j.balance j.nonneg j.triangle t]

lemma base_bound (j : Jump) (L R : ℝ) :
    raw j L + raw j R + defect j L R ≤ 2*j.c := by
  rw [defect_eq,←le_sub_iff_add_le',abs_le]
  constructor <;> linarith only [bound_raw j L,bound_raw j R]

lemma finite (j : Jump) (hc : j.c = 0) (L R : ℝ) :
    j.score flat L + j.score flat R + defect j L R ≤ 2*j.base := by
  have v := base_bound j L R
  rw [hc] at v
  simp only [Jump.score,Jump.extra,flat]
  unfold raw at v
  linarith only [v]

lemma min_shift (t x z : ℝ) :
    min 0 z ≤ min t (x+z)-min t x ∧ min t (x+z)-min t x ≤ max 0 z := by
  constructor
  · rw [le_sub_iff_add_le]
    exact le_min (by linarith [min_le_left t x,min_le_left 0 z])
      (by linarith [min_le_right t x,min_le_right 0 z])
  · rw [sub_le_iff_le_add]
    rcases le_total t x with a|a
    · rw [min_eq_left a]
      linarith [min_le_left t (x+z),le_max_left 0 z]
    · rw [min_eq_right a]
      linarith [min_le_right t (x+z),le_max_right 0 z]

lemma shift (L R x z : ℝ) :
    |min L (x+z)+min R (x+z)-z-(min L x+min R x)| ≤ |z| := by
  have u := min_shift L x z
  have v := min_shift R x z
  rw [abs_le]
  rcases le_total z 0 with hz|hz
  · rw [abs_of_nonpos hz]
    rw [min_eq_right hz,max_eq_left hz] at u v
    constructor <;> linarith
  · rw [abs_of_nonneg hz]
    rw [min_eq_left hz,max_eq_right hz] at u v
    constructor <;> linarith

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
variable {Z : Y → ℝ}

lemma smooth_shift (hi : Integrable Z μ) (L R x : ℝ) :
    |smooth μ Z L x + smooth μ Z R x - (∫ y, Z y ∂μ) - (min L x+min R x)| ≤
      ∫ y, |Z y| ∂μ := by
  let c := min L x+min R x
  have h₀ := (smoothInt hi L x).add (smoothInt hi R x)
  have a := integral_mono ((integrable_const c).sub hi.abs) (h₀.sub hi)
    (fun y => (show c-|Z y| ≤ min L (x+Z y)+min R (x+Z y)-Z y by
      unfold c
      linarith only [(abs_le.mp (shift L R x (Z y))).1]))
  have b := integral_mono (h₀.sub hi) ((integrable_const c).add hi.abs)
    (fun y => (show min L (x+Z y)+min R (x+Z y)-Z y ≤ c+|Z y| by
      unfold c
      linarith only [(abs_le.mp (shift L R x (Z y))).2]))
  erw [integral_sub (integrable_const _) hi.abs, integral_sub h₀ hi,
    integral_add (smoothInt hi L x) (smoothInt hi R x)] at a
  erw [integral_add (integrable_const _) hi.abs, integral_sub h₀ hi,
    integral_add (smoothInt hi L x) (smoothInt hi R x)] at b
  have hc : (∫ _ : Y, c ∂μ) = c := by simp
  rw [hc] at a b
  unfold c at a b
  rw [abs_le]
  unfold smooth
  constructor <;> linarith only [a,b]



lemma uniform (hi : Integrable Z μ) (w : ℝ) (j : Jump) (L R : ℝ) :
    j.score (smoothKernel hi w) L + j.score (smoothKernel hi w) R + defect j L R ≤
      2*j.base + 2*j.c + 4*(∫ y, |Z y| ∂μ) := by
  have hneg (x : ℝ) :
      |smooth μ (fun y => -Z y) L x + smooth μ (fun y => -Z y) R x +
        (∫ y, Z y ∂μ) - (min L x+min R x)| ≤ ∫ y, |Z y| ∂μ := by
    simpa only [integral_neg,sub_neg_eq_add,abs_neg] using
      smooth_shift (show Integrable (fun y => -Z y) μ from hi.neg) L R x
  have h := base_bound j L R
  unfold raw at h
  simp only [Jump.score,Jump.extra,smoothKernel]
  linarith only [h,(abs_le.mp (smooth_shift hi L R j.u)).2,(abs_le.mp (hneg j.d)).2,
    (abs_le.mp (smooth_shift hi L R j.a)).1,(abs_le.mp (hneg j.a)).1,
    (abs_le.mp (smooth_shift hi L R j.b)).1,(abs_le.mp (hneg j.b)).1]

lemma typical (k : Kernel) (j : Jump) {L R : ℝ}
    (hL : L ≤ j.u) (hR : j.d ≤ R) (hm : 0 ≤ k.mean) (hwidth : 0 ≤ k.width)
    (ha : L+k.width ≤ j.a) (hb : L+k.width ≤ j.b)
    (ha' : j.a+k.width ≤ R) (hb' : j.b+k.width ≤ R) :
    j.score k L + j.score k R + defect j L R ≤ 2*j.base + 4*k.tail := by
  have hu : k.r R j.u ≤ min R j.u + k.mean := by
    rw [← min_add_add_right]
    exact le_min ((k.ru _ _).1.trans (le_add_of_nonneg_right hm)) (k.ru _ _).2
  have hv : k.c L j.d ≤ min L j.d :=
    le_min (k.cu _ _).1 ((k.cu _ _).2.trans (sub_le_self _ hm))
  have hc : raw j L+raw j R+defect j L R ≤ 0 := by
    rw [defect_eq,←le_sub_iff_add_le',abs_le]
    unfold raw
    rw [min_eq_left hL,min_eq_right hR,
      min_eq_left (show L ≤ j.a by linarith),min_eq_left (show L ≤ j.b by linarith),
      min_eq_right (show j.a ≤ R by linarith),min_eq_right (show j.b ≤ R by linarith)]
    constructor <;> linarith only [min_le_right R j.u,min_le_left L j.d,j.balance]
  unfold raw at hc
  rw [min_eq_left hL,min_eq_right hR,
    min_eq_left (show L ≤ j.a by linarith),min_eq_left (show L ≤ j.b by linarith),
    min_eq_right (show j.a ≤ R by linarith),min_eq_right (show j.b ≤ R by linarith)] at hc
  unfold Jump.score Jump.extra
  linarith only [hc,hu,hv,(k.ru L j.u).1,(k.cu R j.d).2,
    k.left L _ ha,k.left L _ hb,k.right R _ ha',k.right R _ hb']

lemma infinite (j : Jump) (hc : j.c = Real.log 2) (L R : ℝ)
    (hm : 0 ≤ (Squares.kernel 100).mean)
    (hcost : (Squares.kernel 100).cost ≤ 1.1) :
    j.score (Squares.kernel 100) L + j.score (Squares.kernel 100) R + defect j L R ≤
      2*j.base + Real.sqrt 2*Real.exp (-100) +
        6*bit (¬(L+100 ≤ j.a ∧ L+100 ≤ j.b ∧ j.a+100 ≤ R ∧ j.b+100 ≤ R ∧
                  L ≤ j.u ∧ j.d ≤ R)) := by
  by_cases h : L+100 ≤ j.a ∧ L+100 ≤ j.b ∧ j.a+100 ≤ R ∧ j.b+100 ≤ R ∧
                  L ≤ j.u ∧ j.d ≤ R
  · rw [bit_not (not_not.mpr h)]
    obtain ⟨a,b,c,d,e,f⟩ := h
    have htail : (Squares.kernel 100).tail ≤ Real.sqrt 2/4*Real.exp (-100) :=
      Squares.spillBound (by linarith [cutoffBound])
    apply (typical _ j e f hm (by change (0:ℝ) ≤ 100; norm_num) a b c d).trans
    linarith only [htail]
  · rw [bit_of h]
    have u : _ ≤ 2*j.base + 2*j.c + 4*(Squares.kernel 100).cost :=
      uniform Squares.integrableX 100 j L R
    apply u.trans
    have he : 0 ≤ Real.sqrt 2*Real.exp (-100) := by positivity
    linarith only [hc,he,hcost,Real.log_two_lt_d9]

/-- The score on the selected coordinates, expressed as two switches. -/
lemma integral_identity {k : Kernel} (C : Charts k) (j : Jump) (L R : ℝ) :
    (∫ s, (choose L (C.R j) (C.W j) s + choose R (C.R j) (C.W j) s)) =
      j.score k L+j.score k R := by
  rw [integral_add (C.single j L).1 (C.single j R).1,(C.single j L).2,(C.single j R).2]


open Squares

lemma outer {V : Type*} {z w : V → ℂ} {x q y : V} {j : Jump}
    (D : Distances z w x q y j) {L R : ℝ}
    (ha : L+100 ≤ j.a) (hb : L+100 ≤ j.b)
    (ha' : j.a+100 ≤ R) (hb' : j.b+100 ≤ R) :
    L ≤ j.u ∧ j.d ≤ R := by
  have aux {u a b r : ℝ} (h : Real.exp u ≤ Real.exp a+Real.exp b)
      (a' : a+100 ≤ r) (b' : b+100 ≤ r) : u ≤ r := by
    have e : Real.exp u ≤ Real.exp (Real.log 2 + (r-100)) := by
      rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
      linarith only [h,Real.exp_le_exp.mpr (show a ≤ r-100 by linarith),
        Real.exp_le_exp.mpr (show b ≤ r-100 by linarith)]
    linarith only [Real.exp_le_exp.mp e,Real.log_two_lt_d9]
  have hz := norm_sub_le (z x-z q) (z y-z q)
  have hw := norm_sub_le (w x-w q) (w y-w q)
  rw [sub_sub_sub_cancel_right,D.za,D.zb,D.zu] at hz
  rw [sub_sub_sub_cancel_right,D.wa,D.wb,D.wd] at hw
  exact ⟨neg_le_neg_iff.mp (aux (r := -L) hz (by linarith) (by linarith)),aux hw ha' hb'⟩

/-- Real square grids at an infinite place. Only the first two 
displacement estimates are needed beyond the earlier square-grid API. -/
theorem integral_square {V : Type*} {z w : V → ℂ} {x q y : V} {j : Jump}
    (D : Distances z w x q y j) (hc : j.c = Real.log 2) (L R : ℝ)
    (hm : 0 ≤ (Squares.kernel 100).mean) (hcost : (Squares.kernel 100).cost ≤ 1.1) :
    (∫ s, (Distances.switch z w x q y L s + Distances.switch z w x q y R s)) +
      defect j L R ≤ 2*j.base + Real.sqrt 2*Real.exp (-100) +
        6*bit (¬(L+100 ≤ j.a ∧ L+100 ≤ j.b ∧ j.a+100 ≤ R ∧ j.b+100 ≤ R)) := by
  rw [integral_add (D.switched 100 L).1 (D.switched 100 R).1,
    (D.switched 100 L).2,(D.switched 100 R).2]
  apply (infinite j hc L R hm hcost).trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact bitMono fun h ⟨ha,hb,hc,hd⟩ => h ⟨ha,hb,hc,hd,outer D ha hb hc hd⟩

end Clipping

end RichCircles.Quant
end
