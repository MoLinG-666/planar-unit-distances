module
public import QuantNumBase
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section
noncomputable section
namespace RichCircles.Quant
set_option maxHeartbeats 800000

open Finset

/-! ## A.8. The numerical single-grid estimate (37).

We use one supporting line of the concave power, at 1/9, instead of
inverting the power after Jensen. This eliminates fractional exponents
from the final small-class optimization.
-/

lemma label_agreement {a β η h ℓ : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hβ : 0 ≤ β)
    (hh : h ≤ 1/10^90) (hη : η ≤ 1/10^90) (hl : 0 ≤ ℓ)
    (sum : 1-β ≤ (1-h)*a^gamma+h)
    (outside : ℓ ≤ β+2*(1-a)+2*η*ℓ) :
    ℓ ≤ 8*β := by
  have h1 := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ a-1 by linarith) gamma_pos.le (show gamma ≤ 1 by norm_num [gamma])
  rw [show 1+(a-1)=a by ring] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1-h by linarith)
  have h3 := mul_le_mul_of_nonneg_right hh (show 0 ≤ 1-a by linarith)
  have h4 := mul_le_mul_of_nonneg_right hη hl
  unfold gamma at *
  linarith only [sum,h2,h3,h4,hβ,outside]

def cutGain (s : ℝ) := 1-s^(1+gamma)-(1-s)^(1+gamma)

lemma quarter : 0.15 < cutGain (1/4) := by
  have h1 : (1/4:ℝ)^gamma ≤ 0.634 := pow_gamma_le (by norm_num) (by norm_num) (by norm_num)
  have h2 : (3/4:ℝ)^gamma ≤ 0.91 := pow_gamma_le (by norm_num) (by norm_num) (by norm_num)
  unfold cutGain
  rw [show (1:ℝ)-1/4 = 3/4 by norm_num, Real.rpow_add (by norm_num : (0:ℝ)<1/4),
    Real.rpow_add (by norm_num : (0:ℝ)<3/4),Real.rpow_one,Real.rpow_one]
  linarith

lemma cut_symm (s : ℝ) : cutGain (1-s) = cutGain s := by
  unfold cutGain
  rw [sub_sub_cancel]
  ring

lemma gain_ray {s x : ℝ} (hs : 0 ≤ s) (hsx : s ≤ x) (hx : 0 < x) (hx' : x ≤ 1) :
    (s/x)*cutGain x ≤ cutGain s := by
  have cv := (convexOn_rpow (show 1 ≤ 1+gamma by linarith [gamma_pos])).2
  have a := div_nonneg hs hx.le
  have b : 0 ≤ 1-s/x := sub_nonneg.mpr ((div_le_iff₀ hx).mpr (by linarith))
  have c : s/x + (1-s/x) = 1 := by ring
  have l := cv (show x ∈ Set.Ici (0:ℝ) from hx.le)
    (show (0:ℝ) ∈ Set.Ici (0:ℝ) from le_rfl) a b c
  have r := cv (show 1-x ∈ Set.Ici (0:ℝ) from sub_nonneg.mpr hx')
    (show (1:ℝ) ∈ Set.Ici (0:ℝ) from zero_le_one) a b c
  simp only [smul_eq_mul,mul_zero,add_zero,div_mul_cancel₀ _ hx.ne',
    Real.zero_rpow (show 1+gamma ≠ 0 by linarith [gamma_pos])] at l
  simp only [smul_eq_mul,Real.one_rpow,mul_one,mul_sub,div_mul_cancel₀ _ hx.ne',
    show s/x-s+(1-s/x)=1-s by ring] at r
  unfold cutGain
  linarith only [l,r]

lemma cut_slopes {s h : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (hh : h ≤ 0.001) :
    (s ≤ 3/4 → 0.19*s ≤ (1-h)*cutGain s) ∧
    (3/4 ≤ s → 0.59*(1-s) ≤ (1-h)*cutGain s) := by
  constructor
  · intro hq
    have a := gain_ray hs hq (by norm_num) (by norm_num)
    rw [show cutGain (3/4) = cutGain (1/4) by rw [show (3:ℝ)/4 = 1-1/4 by norm_num,cut_symm]] at a
    have p : 0.2*s ≤ cutGain s := by
      linarith only [a,mul_le_mul_of_nonneg_left quarter.le hs]
    linarith only [p,hs,mul_le_mul_of_nonneg_left p (show 0 ≤ 1-h by linarith),
      mul_le_mul_of_nonneg_right hh hs]
  · intro hq
    have a := gain_ray (sub_nonneg.mpr hu) (show 1-s ≤ 1/4 by linarith)
      (by norm_num) (by norm_num)
    rw [cut_symm] at a
    have p : 0.6*(1-s) ≤ cutGain s := by
      linarith only [a,mul_le_mul_of_nonneg_left quarter.le (sub_nonneg.mpr hu)]
    linarith only [p,hu,mul_le_mul_of_nonneg_left p (show 0 ≤ 1-h by linarith),
      mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hu)]

lemma class_tangent (x : ℝ) (hx : 0 ≤ x) :
    x^(1+gamma) ≤ 0.3283*x + 1.4553*x^2 := by
  have h0 := rpow_one_add_le_one_add_mul_self (show -1 ≤ 9*x-1 by linarith)
    gamma_pos.le (show gamma ≤ 1 by norm_num [gamma])
  rw [show 1+(9*x-1)=9*x by ring] at h0
  have h1 : (1/9:ℝ)^gamma ≤ 0.49 := pow_gamma_le (by norm_num) (by norm_num) (by norm_num)
  have h := mul_le_mul h1 h0 (by positivity) (by norm_num)
  rw [← Real.mul_rpow (by norm_num) (by positivity),show 1/9*(9*x)=x by ring] at h
  rw [Real.rpow_add_of_nonneg hx zero_le_one gamma_pos.le,Real.rpow_one]
  unfold gamma at *
  linarith only [mul_le_mul_of_nonneg_left h hx]

/-- The lower-mass rectangles force a nontrivial Euclidean norm. -/
lemma small_classes {α : Type*} {A : Finset α} {s p b : α → ℝ} {h e y Z : ℝ}
    (hs : ∀ i ∈ A, 0 ≤ s i) (hs' : ∀ i ∈ A, s i ≤ 3/4)
    (hb : ∀ i ∈ A, 0 ≤ b i)
    (sum : ∑ i ∈ A, s i ≤ 1) (bad : ∑ i ∈ A, b i ≤ 2*e)
    (hh : h ≤ 0.001) (he : 0 ≤ e)
    (matchMass : 0.5-e-h ≤ ∑ i ∈ A, (s i)^(1+gamma))
    (cuts : ∀ i ∈ A, (1-h)*cutGain (s i) ≤ p i+b i)
    (pairs : ∑ i ∈ A, (p i)^2 ≤ y*Z) :
    1/16 < Real.sqrt (y*Z)+3*e := by
  let u := Real.sqrt (∑ i ∈ A, (s i)^2)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u^2 = ∑ i ∈ A, (s i)^2 := Real.sq_sqrt (by positivity)
  have a := Finset.sum_le_sum (s:=A) (fun i hi => class_tangent _ (hs i hi))
  rw [sum_add_distrib,←mul_sum,←mul_sum,←hu2] at a
  have b1 : 0.19*u^2 ≤ ∑ i ∈ A, (s i*p i + u*b i) := by
    rw [hu2, mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have b2 := ((cut_slopes (hs i hi) ((hs' i hi).trans (by norm_num)) hh).1
      (hs' i hi)).trans (cuts i hi)
    have b3 : s i ≤ u := Real.le_sqrt_of_sq_le (single_le_sum
      (f := fun j => (s j)^2) (fun _ _ => sq_nonneg _) hi)
    linarith only [mul_le_mul_of_nonneg_left b2 (hs i hi),
      mul_le_mul_of_nonneg_right b3 (hb i hi)]
  rw [sum_add_distrib,←mul_sum] at b1
  have cs : ∑ i ∈ A, s i*p i ≤ u*Real.sqrt (y*Z) :=
    (Real.sum_mul_le_sqrt_mul_sqrt A s p).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt pairs) hu)
  have b2 : 0.19*u ≤ Real.sqrt (y*Z)+2*e := by
    rcases eq_or_lt_of_le hu with z|v
    · rw [←z, mul_zero]; positivity
    · apply le_of_mul_le_mul_left _ v
      linarith only [cs,b1,mul_le_mul_of_nonneg_left bad hu]
  by_contra! v
  have small : u ≤ 0.33 := by linarith only [v,b2,he]
  linarith only [a,b2,v,small,he,hh,matchMass,sum,mul_le_mul_of_nonneg_left small hu]


/-- Numerical version of (37) from the cut inequalities and the
conditional double-agreement, bad-edge and matching counts. -/
lemma grid_minority {α : Type*} {A : Finset α} {s p b : α → ℝ}
    {h η y Z f D ι : ℝ}
    (hs : ∀ i ∈ A, 0 ≤ s i) (hb : ∀ i ∈ A, 0 ≤ b i)
    (sum : ∑ i ∈ A, s i ≤ 1) (bad : ∑ i ∈ A, b i ≤ 2*(D+ι))
    (hh : h ≤ 0.001) (hη : η ≤ 0.001) (hy : 0 ≤ y) (hy' : y ≤ 1/2)
    (hD : 0 ≤ D) (hi : 0 ≤ ι) (hZ : 0 ≤ Z) (hf : f ≤ y+D)
    (matchMass : 0.5-(D+ι)-h ≤ ∑ i ∈ A, (s i)^(1+gamma))
    (cuts : ∀ i ∈ A, (1-h)*cutGain (s i) ≤ p i+b i)
    (compl : ∀ i ∈ A, 3/4 < s i →
        (1-η)*y ≤ p i+(D+ι)+(1-s i)^(1+gamma))
    (pairs : ∑ i ∈ A, (p i)^2 ≤ y*Z) :
    f ≤ 64*Z+49*(D+ι) := by
  have first : y/8 ≤ Real.sqrt (y*Z)+3*(D+ι) := by
    by_cases small : ∀ i ∈ A, s i ≤ 3/4
    · exact (show y/8 ≤ 1/16 by linarith).trans
        (small_classes hs small hb sum bad hh (by positivity) matchMass cuts pairs).le
    push Not at small
    obtain ⟨i,hi',big⟩ := small
    have hu : s i ≤ 1 := (single_le_sum hs hi').trans sum
    have hp : p i ≤ Real.sqrt (y*Z) := Real.le_sqrt_of_sq_le
      ((single_le_sum (f:= fun j => (p j)^2) (fun _ _ => sq_nonneg _) hi').trans pairs)
    have bl : b i ≤ 2*(D+ι) := (single_le_sum hb hi').trans bad
    have c := ((cut_slopes (hs i hi') hu hh).2 big.le).trans (cuts i hi')
    have k := Real.rpow_le_self_of_le_one (sub_nonneg.mpr hu)
      (show 1-s i ≤ 1 by linarith [hs i hi']) (show 1 ≤ 1+gamma by linarith [gamma_pos])
    linarith only [hD,hi,hy,hp,bl,c,k,compl i hi' big,Real.sqrt_nonneg (y*Z),
      mul_le_mul_of_nonneg_right hη hy]
  have second : 8 * Real.sqrt (y*Z) ≤ y/2 + 32*Z := by
    have v : 0 ≤ y/2 + 32*Z := by positivity
    nlinarith only [v,sq_nonneg (y/2-32*Z),
      Real.sq_sqrt (show 0 ≤ y*Z by positivity)]
  linarith only [first,second,hf,hi]

end RichCircles.Quant
end
