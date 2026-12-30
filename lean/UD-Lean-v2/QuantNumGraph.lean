module
public import QuantNumGrid
public import ActualRates
public import EndFan

@[expose] public section
noncomputable section
namespace RichCircles.Quant
set_option maxHeartbeats 800000

open Finset Cuts Walk Cuts.Arithmetic
open scoped Classical

/-! ## A.1. The maximizing graph of an actual retained incidence relation.

The qualitative API indexes its maximization by a parameter b with
exponent 1/(2*(b-1)).  Here this parameter only selects the exponent
0.33. The *density hypothesis* throughout is made with exponent 3.02.
-/

def selector : ℝ := 83/33
lemma selector_gt : 2 < selector := by norm_num [selector]
lemma selector_eq : Pick.gamma selector = gamma := by
  norm_num [Pick.gamma, selector, gamma]

lemma density_power {k t : ℝ} (hk : 0 < k) (ht : 0 < t)
    (h : k^2*(t^gamma)^2 ≤ 128*k^(3.02:ℝ)*t) :
    1 / 128 ≤ (k^3*t)^(0.34:ℝ) := by
  have ek : k^2*(k^3)^(0.34:ℝ) = k^(3.02:ℝ) := by
    rw [← Real.rpow_natCast_mul hk.le,← Real.rpow_natCast,← Real.rpow_add hk]
    norm_num
  have et : (t^gamma)^2*t^(0.34:ℝ) = t := by
    rw [← Real.rpow_mul_natCast ht.le,← Real.rpow_add ht]
    norm_num [gamma]
  rw [Real.mul_rpow (by positivity) ht.le]
  apply le_of_mul_le_mul_left _ (show 0 < k^2*(t^gamma)^2 by positivity)
  calc
    _ ≤ (128*k^(3.02:ℝ)*t)*(1/128) := mul_le_mul_of_nonneg_right h (by norm_num)
    _ = k^2*(k^3)^(0.34:ℝ) * ((t^gamma)^2*t^(0.34:ℝ)) := by rw [ek,et]; ring
    _ = _ := by ring

lemma density_lower {k t : ℝ} (hk : 0 < k) (ht : 0 < t)
    (h : 1 / 128 ≤ (k^3*t)^(0.34:ℝ)) :
    1 / 2^24 ≤ k^3*t := by
  apply (Real.rpow_le_rpow_iff (by norm_num : (0:ℝ) ≤ 1 / 2^24)
    (by positivity : 0 ≤ k^3*t) (by norm_num : (0:ℝ) < 0.34)).mp
  apply le_trans _ h
  convert ratpow_le (by norm_num : (0:ℝ) ≤ 1 / 2^24) (by norm_num : (0:ℝ) ≤ 1 / 128)
    (p:=34) (q:=100) (by norm_num) (by norm_num) using 1 ; norm_num

lemma density_gamma {k t : ℝ} (hk : 0 < k) (ht : 0 < t)
    (h : 1 / 2^24 ≤ k^3*t) :
    k^(0.01:ℝ)/2^8 ≤ k*t^gamma := by
  have h1 : (1:ℝ)/2^8 ≤ ((1:ℝ)/2^24)^gamma := by
    simpa only [gamma,Nat.cast_ofNat] using
      (le_ratpow (by norm_num : (0:ℝ) ≤ 1 / 2^8) (by norm_num : (0:ℝ) ≤ 1 / 2^24)
        (p:=33) (q:=100) (by norm_num) (by norm_num))
  have h2 := h1.trans (Real.rpow_le_rpow (by norm_num) h gamma_pos.le)
  have e : k^(0.01:ℝ)*(k^3)^gamma = k := by
    rw [← Real.rpow_natCast_mul hk.le,← Real.rpow_add hk]
    norm_num [gamma]
  rw [Real.mul_rpow (by positivity) ht.le] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ k^(0.01:ℝ) by positivity)
  rw [← mul_assoc,e,← mul_div_assoc,mul_one] at h3
  exact h3

lemma large_k {k : ℝ} (h : tStar^300 ≤ k) :
    10^90 ≤ k^(0.01:ℝ) / 2^11 := by
  have ht : 0 < tStar := by norm_num [tStar]
  have hl := Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 0.01)
  rw [←Real.rpow_natCast_mul ht.le,
    show ((300:ℕ):ℝ)*0.01 = 3 by norm_num,Real.rpow_ofNat] at hl
  exact le_trans (by norm_num [tStar] : (10:ℝ)^90 ≤ tStar^3 / 2^11)
    (div_le_div_of_nonneg_right hl (by norm_num))

namespace MaxGraph
variable {X : Pick.Input} (j : Pick.Choice X selector)
abbrev G := j.graph selector_gt

lemma maximal : Pick.Maximal (G j).edge j.A j.C gamma := by
  rw [← selector_eq]
  exact j.maxGraph selector_gt

lemma sizePower (e : X.many 3.02) :
    1 / 128 ≤ (X.k^3*j.T)^(0.34:ℝ) := by
  have m : 0 < X.m := Pick.size0 X.Q
  have k := X.pos
  have t : 0 < j.T := j.win.den
  apply density_power k t
  apply le_of_mul_le_mul_left _ (show 0 < X.m^2*j.T^2 by positivity)
  calc
    _ = (X.m*X.k*j.T^gamma*j.T)^2 := by ring
    _ ≤ (8*j.L)^2 := pow_le_pow_left₀ (by positivity)
      (by simpa only [selector_eq] using j.lower selector_gt) _
    _ ≤ 64 * (2 * X.m * X.N^2 * j.T^3) := by linarith only [j.upperL selector_gt]
    _ ≤ 64 * (2 * X.m * (X.m*X.k^(3.02:ℝ)) * j.T^3) := by
      unfold Pick.Input.many at e
      gcongr
    _ = _ := by ring

lemma size_lower (e : X.many 3.02) : 1 / 2^24 ≤ X.k^3 * j.T :=
  density_lower X.pos j.win.den (sizePower j e)

lemma centers (e : X.many 3.02) : X.k^(0.01:ℝ)/2^11 ≤ (G j).dQ := by
  have m : 0 < X.m := Pick.size0 X.Q
  have k := X.pos
  have t : 0 < j.T := j.win.den
  have v : X.k*j.T^gamma ≤ 8*(G j).dQ := by
    change _ ≤ 8*(j.L*(1/(X.m*j.T)))
    rw [←mul_div_assoc,mul_one,←mul_div_assoc,le_div_iff₀ (by positivity)]
    have hl := j.lower selector_gt
    rw [selector_eq] at hl
    linarith only [hl]
  linarith only [v,density_gamma k t (size_lower j e)]


lemma many4 (e : X.many 3.02) : X.N^2 ≤ X.m*X.k^4 := by
  have z := Real.rpow_le_rpow_of_exponent_le (by linarith [X.rich] : 1 ≤ X.k)
    (by norm_num : (3.02:ℝ) ≤ 4)
  rw [show X.k^(4:ℝ) = X.k^4 by norm_num] at z
  exact e.trans (mul_le_mul_of_nonneg_left z (Pick.size0 X.Q).le)

lemma points (e : X.many 3.02) (hd : 1 ≤ (G j).dQ) :
    X.N / X.k^4 ≤ (G j).dP := by
  have k := X.pos
  apply le_trans _ (j.ratio selector_gt hd)
  rw [div_le_div_iff₀ (by positivity) (Pick.size0 X.P),←sq]
  exact many4 e

lemma edges (e : X.many 3.02) (hd : 2^24 ≤ (G j).dQ) :
    X.N^2 / X.k^7 ≤ (G j).edges := by
  have k := X.pos
  have m : 0 < X.m := Pick.size0 X.Q
  have t : 0 < j.T := j.win.den
  have h₁ : 1 ≤ (G j).dQ*(X.k^3*j.T) := by
    exact le_trans (by norm_num : (1:ℝ) ≤ 2^24 * (1 / 2^24))
      (mul_le_mul hd (size_lower j e) (by norm_num) (G j).posQ.le)
  have h₂ : j.L ≤ (G j).edges := by
    change Pick.excess (G j).edge ≤ _
    rw [Pick.excess,Pick.totalG]
    exact sub_le_self _ (Nat.cast_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ X.m * X.k^4 := many4 e
    _ ≤ X.m * X.k^4 * ((G j).dQ*(X.k^3*j.T)) := le_mul_of_one_le_right (by positivity) h₁
    _ = j.L * X.k^7 := by
      change X.m * X.k^4 * ((j.L * (1/(X.m*j.T)))*(X.k^3*j.T)) = _
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (by positivity)

lemma atoms (e : X.many 3.02) (hd : 2^24 ≤ (G j).dQ) (x : j.s) :
    (G j).wp x ≤ X.k^8 / X.N := by
  have k := X.pos
  have n : 0 < X.N := Pick.size0 X.P
  have u := Split.upperPoint (G j) (le_trans (by norm_num : (2:ℝ) ≤ 2^24) hd) x
  rw [Fintype.card_coe] at u
  have h : (j.s.card:ℝ) ≤ X.N := by
    change _ ≤ (Fintype.card X.P:ℝ)
    exact_mod_cast card_le_univ _
  unfold Graph.wp
  calc
    _ ≤ (X.k*X.N) / (X.N^2/X.k^7) := div_le_div₀ (by positivity)
      (u.trans (mul_le_mul X.rich h (Nat.cast_nonneg _) k.le)) (by positivity) (edges j e hd)
    _ = _ := by field_simp

/-- Full degree and point mass conclusions with the actual maximizing
graph. They hold for every maximizer of the prescribed score. -/
structure Bounds : Prop where
  dQ : 10^90 ≤ (G j).dQ
  dP : X.N / X.k^4 ≤ (G j).dP
  edge : X.N^2 / X.k^7 ≤ (G j).edges
  atom : ∀ x, (G j).wp x ≤ X.k^8 / X.N
  maximal : Pick.Maximal (G j).edge j.A j.C gamma
  model : Nonempty (Reduction.Model (G j))

theorem bounds (e : X.many 3.02) (hk : tStar^300 ≤ X.k) : Bounds j := by
  have h := (large_k hk).trans (centers j e)
  have h' : 2^24 ≤ (G j).dQ := le_trans (by norm_num : (2:ℝ)^24 ≤ 10^90) h
  exact ⟨h,points j e (le_trans (by norm_num : (1:ℝ) ≤ 2^24) h'),
    edges j e h',atoms j e h',maximal j,j.realize selector_gt⟩

end MaxGraph

end RichCircles.Quant
end
