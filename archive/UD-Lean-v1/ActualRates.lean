module
public import ActualSize
public import ActualAgree

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk Finset Filter GridPatterns
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {π : Partition Q} {p : Params}


namespace Pick
variable {b δ : ℝ}
def power (δ : ℝ) := Real.log 2 * (8/δ^8)
lemma posPower (hd : 0 < δ) : 0 < power δ :=
  mul_pos (Real.log_pos (by norm_num)) (by positivity)
omit [Nonempty P] in
lemma state (G : Graph P Q) (δ : ℝ) : (2:ℝ)^G.exponent δ = (G.K+1)^power δ := by
  have h : 0 < G.K+1 := by linarith [G.K_ge]
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),Real.rpow_def_of_pos h,Graph.exponent,power]
  congr 1;ring

namespace Choice
variable {X : Input} (j : Choice X b) (hb : 2 < b)
lemma ratio (u : 1 ≤ (j.graph hb).dQ) : X.m/X.N ≤ (j.graph hb).dP := by
  have n : 0 < X.N := size0 X.P
  have m : 0 < X.m := size0 X.Q
  have t : 0 < j.T := j.win.den
  apply (le_mul_of_one_le_right (div_nonneg m.le n.le) u).trans_eq
  change X.m/X.N*(j.L*(1/(X.m*j.T))) = j.L*(1/(X.N*j.T))
  field_simp

lemma pointBound (e : X.many b) (u : 1 ≤ (j.graph hb).dQ) :
    X.N/X.k^b ≤ (j.graph hb).dP := by
  have k := X.pos
  apply le_trans _ (j.ratio hb u)
  rw [div_le_div_iff₀ (by positivity) (size0 X.P),←sq]
  exact e

lemma Kbound (e : X.many b) (u : 1 ≤ (j.graph hb).dQ) :
    (j.graph hb).K + 1 ≤ X.k^(b+3) := by
  have n : 0 < X.N := size0 X.P
  have m : 0 < X.m := size0 X.Q
  have k := X.pos
  have hk : 1 ≤ X.k^(b+1) := Real.one_le_rpow (by linarith [X.rich]) (by linarith)
  have h : (j.graph hb).K ≤ 2*X.k^(b+1) := by
    refine max_le (by linarith) ?_
    have z := (j.graph hb).posP
    have y := (j.graph hb).posQ
    apply (div_le_iff₀ (by positivity)).mpr
    have r := j.ratio hb u
    calc
      _ ≤ 2*(X.m*X.k) := by linarith only [j.upper hb]
      _ ≤ 2*X.k^(b+1)*((X.m/X.N)^2*1) := by
        rw [Real.rpow_add k,Real.rpow_one,div_pow,mul_one,←mul_div_assoc,le_div_iff₀ (by positivity)]
        unfold Input.many at e
        linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ 2*X.m*X.k by positivity)]
      _ ≤ _ := by gcongr
  rw [show b+3=b+1+2 by ring,Real.rpow_add k,Real.rpow_two]
  have g : (4:ℝ) ≤ X.k^2 := by nlinarith [X.rich]
  linarith only [h,hk,mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ X.k^(b+1))]

lemma partitionRate (hd : 0 < δ) (e : X.many b) (u : 1 ≤ (j.graph hb).dQ)
    (hk : 2/δ ≤ X.k)
    (hN : X.k^((b+3)*power δ+b+1) ≤ X.N) :
    (2:ℝ)^((j.graph hb).exponent δ)/(j.graph hb).dP ≤ δ/2 := by
  have k := X.pos
  have n : 0 < X.N := size0 X.P
  rw [state _ δ]
  have s := Real.rpow_le_rpow (show 0 ≤ (j.graph hb).K+1 by linarith [(j.graph hb).K_ge])
    (j.Kbound hb e u) (posPower hd).le
  rw [←Real.rpow_mul k.le] at s
  apply (div_le_div₀ (by positivity) s (by positivity) (j.pointBound hb e u)).trans
  rw [div_div_eq_mul_div,div_le_iff₀ n]
  have hh : 1 ≤ δ/2*X.k := by linarith only [(div_le_iff₀ hd).mp hk]
  calc
    _ ≤ X.k^((b+3)*power δ)*X.k^b*(δ/2*X.k) := le_mul_of_one_le_right (by positivity) hh
    _ = δ/2*X.k^((b+3)*power δ+b+1) := by rw [Real.rpow_add k,Real.rpow_add k,Real.rpow_one];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN (by positivity)
end Choice
end Pick

end RichCircles.Cuts.Arithmetic
end
