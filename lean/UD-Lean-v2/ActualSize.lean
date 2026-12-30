module
public import ActualRetain

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk Finset Filter GridPatterns
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {π : Partition Q} {p : Params}


namespace Pick
variable {b : ℝ}
def factor (b : ℝ) := ((1:ℝ)/128)^(1/(b-2))
lemma factor0 (b : ℝ) : 0 < factor b := by unfold factor;positivity

lemma densityPower (hb : 2 < b) {k T : ℝ} (hk : 0 < k) (ht : 0 < T)
    (h : k^2*(T^gamma b)^2 ≤ 128*k^b*T) : factor b ≤ k*(T^gamma b)^2 := by
  have p : 0 < b-2 := by linarith
  have a : ((T^gamma b)^2)^(b-2) * (T^gamma b)^2 = T := by
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ T^gamma b)]
    rw [← Real.rpow_mul ht.le,← Real.rpow_natCast,←Real.rpow_mul ht.le,← Real.rpow_add ht]
    have e : gamma b*((2:ℕ):ℝ)*(b-2)+gamma b*(2:ℕ) = 1 := by
      unfold gamma
      have : 0 < b-1 := by linarith
      push_cast;field_simp;ring
    rw [←mul_assoc,e,Real.rpow_one]
  apply (Real.rpow_le_rpow_iff (factor0 _).le (by positivity) p).mp
  unfold factor
  rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤1/128),div_mul_cancel₀ _ p.ne',Real.rpow_one,
      Real.mul_rpow hk.le (by positivity),Real.rpow_sub hk,Real.rpow_two]
  apply le_of_mul_le_mul_right _ (show 0 < k^2*(T^gamma b)^2 by positivity)
  calc
    _ ≤ (1/128)*(128*k^b*T) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = k^b * T := by ring
    _ = _ := by
      conv_lhs => rhs; rw [← a]
      field_simp

namespace Choice
variable {X : Input} (j : Choice X b) (hb : 2 < b)
include hb
lemma lower : X.m * X.k * (j.T^gamma b) * j.T ≤ 8*j.L := by
  have d := j.win.den
  have h := j.win.best univ univ
  rw [whole,score,div_le_div_iff₀ (by positivity) (by positivity)] at h
  have hu : (2:ℝ)^(1+gamma b) ≤ 4 := by
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 1+gamma b ≤ 2 by linarith [gamma1 hb])).trans
    norm_num
  have ha : X.m*X.k ≤ 2*excess X.E := by
    rw [excess,X.retained]
    change X.m*X.k ≤ 2*(X.m*X.k-X.m)
    linarith only [mul_le_mul_of_nonneg_left X.rich (size0 X.Q).le]
  have he : excess X.E * j.T^(1+gamma b) ≤ j.L * (2:ℝ)^(1+gamma b) := by
    unfold L
    conv_rhs => rw [excess,subTotal,Fintype.card_coe]
    exact h
  rw [Real.rpow_add d,Real.rpow_one] at he
  linarith only [he,mul_le_mul_of_nonneg_right ha (show 0 ≤ j.T*j.T^gamma b by unfold T;positivity),
    mul_le_mul_of_nonneg_left hu j.win.plus.le]
lemma upperL : j.L^2 ≤ 2 * X.m * X.N^2 * j.T^3 := by
  have hh : j.L^2 ≤ (Fintype.card j.t:ℝ)*(2*(Fintype.card j.s:ℝ)^2) := pairBound (j.graph hb) j.win.plus
  rw [Fintype.card_coe,Fintype.card_coe] at hh
  have q : (j.t.card:ℝ) ≤ j.T * X.m := (div_le_iff₀ (size0 X.Q)).mp
    (le_add_of_nonneg_left (div_nonneg (Nat.cast_nonneg _) (size0 X.P).le))
  have x : (j.s.card:ℝ) ≤ j.T * X.N := (div_le_iff₀ (size0 X.P)).mp
    (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (size0 X.Q).le))
  exact hh.trans ((mul_le_mul q (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) x 2)
    (by norm_num)) (by positivity) ((Nat.cast_nonneg _).trans q)).trans_eq (by ring))

lemma sizePower (e : X.many b) : factor b ≤ X.k * (j.T^gamma b)^2 := by
  have m : 0 < X.m := size0 X.Q
  have k := X.pos
  have t : 0 < j.T := j.win.den
  apply densityPower hb k t
  apply le_of_mul_le_mul_left _ (show 0 < X.m^2*j.T^2 by positivity)
  calc
    _ = (X.m*X.k*j.T^gamma b*j.T)^2 := by ring
    _ ≤ (8*j.L)^2 := pow_le_pow_left₀ (by positivity) (j.lower hb) _
    _ ≤ 64 * (2 * X.m * X.N^2 * j.T^3) := by linarith only [j.upperL hb]
    _ ≤ 64 * (2 * X.m * (X.m*X.k^b) * j.T^3) := by
      unfold Input.many at e
      gcongr
    _ = _ := by ring

lemma qbound (e : X.many b) : factor b * X.k ≤ 64*(j.graph hb).dQ^2 := by
  have m : 0 < X.m := size0 X.Q
  have k := X.pos
  have t : 0 < j.T := j.win.den
  have v : X.k*j.T^gamma b ≤ 8*(j.graph hb).dQ := by
    change _ ≤ 8*(j.L*(1/(X.m*j.T)))
    rw [←mul_div_assoc,mul_one,←mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [j.lower hb]
  linarith only [mul_le_mul_of_nonneg_right (j.sizePower hb e) k.le,
    pow_le_pow_left₀ (by positivity) v 2]
end Choice
end Pick

end RichCircles.Cuts.Arithmetic
end
