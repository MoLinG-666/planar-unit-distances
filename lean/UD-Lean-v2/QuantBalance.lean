module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

/-! Section 12, including both integer roundings. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant

def richness (n a : ℝ) : ℕ := ⌊n^(a/3)⌋₊
def degree (n B : ℝ) (k : ℕ) : ℕ := ⌊(n / (k:ℝ)^B)^((1:ℝ)/3)⌋₊
def saving (B δ : ℝ) := (B-3)*δ/9

lemma rounded {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ ⌊x⌋₊ ∧ (⌊x⌋₊ : ℝ) ≤ x ∧ x ≤ 2 * (⌊x⌋₊:ℝ) := by
  have a := (Nat.one_le_floor_iff x).2 hx
  have b : 1 ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast a
  exact ⟨a, Nat.floor_le (by linarith), by linarith [Nat.lt_floor_add_one x]⟩

lemma cubeRoot_cube {x : ℝ} (hx : 0 ≤ x) :
    (x^((1:ℝ)/3))^3 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

lemma floor_richness {n a : ℝ} (hn : 1 ≤ n) (hd : 0 < a) (h : 2 ≤ n^(a/3)) :
    2 ≤ richness n a ∧ (richness n a : ℝ)^(1/a) ≤ n^((1:ℝ)/3) ∧
    n^(a/3) ≤ 2*(richness n a : ℝ) := by
  have he : 2 ≤ richness n a :=
    (Nat.le_floor_iff' (by decide : (2:ℕ) ≠ 0)).2 (by simpa using h)
  obtain ⟨_, hu, hl⟩ := rounded (show 1 ≤ n^(a/3) by linarith)
  refine ⟨he, ?_, hl⟩
  calc
    _ ≤ (n^(a/3))^(1/a) := Real.rpow_le_rpow (Nat.cast_nonneg _) hu (by positivity)
    _ = n^((1:ℝ)/3) := by
      rw [← Real.rpow_mul (by linarith : 0 ≤ n), show a / 3 * (1 / a) = 1 / 3 by field_simp]

lemma room {n B k a δ : ℝ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hs : B/3 ≤ 1/a) (hfit : 1/δ+B/3-2 ≤ 1/a)
    (hr : k^(1/a) ≤ n^((1:ℝ)/3)) :
    1 ≤ (n / k^B)^((1:ℝ)/3) ∧
    k^(1/δ+B-2) * ((n / k^B)^((1:ℝ)/3))^2 ≤ n := by
  have pn : 0 < n := by linarith
  have pk : 0 < k := by linarith
  have bound : k^(B/3) ≤ n^((1:ℝ)/3) := (Real.rpow_le_rpow_of_exponent_le hk hs).trans hr
  have eq : (n / k^B)^((1:ℝ)/3) = n^((1:ℝ)/3) / k^(B/3) := by
    rw [Real.div_rpow pn.le (by positivity), ← Real.rpow_mul pk.le,
      show B * (1 / 3) = B / 3 by ring]
  rw [eq]
  refine ⟨(one_le_div (by positivity)).mpr bound, ?_⟩
  have aux : k^(1/δ+B-2) ≤ n^((1:ℝ)/3)*(k^(B/3))^2 := calc
    _ ≤ k^(1/a)*(k^(B/3))^2 := by
      rw [sq, ← Real.rpow_add pk, ← Real.rpow_add pk]
      exact Real.rpow_le_rpow_of_exponent_le hk (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_right hr (sq_nonneg _)
  calc
    _ ≤ n^((1:ℝ)/3)*(k^(B/3))^2 * (n^((1:ℝ)/3)/k^(B/3))^2 := by gcongr
    _ = (n^((1:ℝ)/3))^3 := by field_simp
    _ = n := cubeRoot_cube pn.le

lemma balanced {n k B : ℝ} (hn : 0 < n) (hk : 0 < k) :
    let z := (n / k^B)^((1:ℝ)/3)
    k*n*z = n^((4:ℝ)/3) / k^((B-3)/3) ∧
      n^2 / (z^2*k^(B-1)) = k*n*z := by
  intro z
  have hz : 0 < z := by unfold z; positivity
  have hz3 : z^3 = n / k^B := cubeRoot_cube (by positivity)
  constructor
  · unfold z
    rw [Real.div_rpow hn.le (by positivity), ← Real.rpow_mul hk.le,
      show (4:ℝ)/3 = 1 + 1/3 by norm_num, Real.rpow_add hn, Real.rpow_one,
      show (B-3)/3 = B*(1/3)-1 by ring, Real.rpow_sub hk, Real.rpow_one]
    field_simp
  · rw [Real.rpow_sub hk, Real.rpow_one, div_eq_iff (by positivity)]
    calc
      n^2 = n * k^B * z^3 := by rw [hz3]; field_simp
      _ = _ := by field_simp

lemma improved_power {n k B a : ℝ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hb : 3 < B) (hb' : B ≤ 6) (h : n^(a/3) ≤ 2*k) :
    n^((4:ℝ)/3) / k^((B-3)/3) ≤ 2*n^((4:ℝ)/3 - saving B a) := by
  have hn' : 0 < n := by linarith
  have hk' : 0 < k := by linarith
  have key : n^(saving B a) ≤ 2*k^((B-3)/3) := calc
    _ = (n^(a/3))^((B-3)/3) := by
      rw [← Real.rpow_mul hn'.le]
      unfold saving
      ring_nf
    _ ≤ (2*k)^((B-3)/3) := Real.rpow_le_rpow (by positivity) h (by linarith)
    _ = (2:ℝ)^((B-3)/3)*k^((B-3)/3) := Real.mul_rpow (by norm_num) hk'.le
    _ ≤ (2:ℝ)^(1:ℝ)*k^((B-3)/3) := by
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)
    _ = _ := by rw [Real.rpow_one]
  rw [Real.rpow_sub hn', ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left key (show 0 ≤ n^((4:ℝ)/3) by positivity)]

/-- Numerical interface for *both* the polynomial and the sweep decompositions. -/
structure Choice (n B δ a : ℝ) (k D : ℕ) : Prop where
  rich : 2 ≤ k
  positive : 1 ≤ D
  parts : (D:ℝ)^2 ≤ n
  sample : (k:ℝ)^(1/δ+B-2) ≤ n / (D:ℝ)^2
  light : (k:ℝ)*n*D ≤ 2 * n^((4:ℝ)/3 - saving B a)
  heavy : n^2 / ((D:ℝ)^2*(k:ℝ)^(B-1)) ≤ 8 * n^((4:ℝ)/3 - saving B a)

set_option maxHeartbeats 700000 in
theorem choose_scales {n B δ a : ℝ} (hn : 1 ≤ n) (hB : 3 < B) (hb : B ≤ 6)
    (hd : 0 < δ) (ha : 0 < a) (hs : B/3 ≤ 1/a)
    (hfit : 1/δ+B/3-2 ≤ 1/a) (h : 2 ≤ n^(a/3)) :
    Choice n B δ a (richness n a) (degree n B (richness n a)) := by
  obtain ⟨hk, hu, hl⟩ := floor_richness hn ha h
  let k : ℝ := richness n a
  have k1 : 1 ≤ k := by unfold k; exact_mod_cast (show 1 ≤ richness n a by omega)
  have pk : 0 < k := by linarith
  have pn : 0 < n := by linarith
  let z := (n / k^B)^((1:ℝ)/3)
  obtain ⟨z1,hroom⟩ := room hn k1 hs hfit hu
  obtain ⟨d1,dle,dge⟩ := rounded z1
  let D : ℝ := ⌊z⌋₊
  have pD : 0 < D := by unfold D z; exact Nat.cast_pos.mpr d1
  have pz : 0 < z := by unfold z; positivity
  have u : k^(1/δ+B-2) * D^2 ≤ n :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pD.le dle 2) (by positivity)) hroom
  obtain ⟨l,r⟩ := balanced (B:=B) pn pk
  have light : k*n*z ≤ 2 * n^((4:ℝ)/3-saving B a) :=
    l.trans_le (improved_power hn k1 hB hb hl)
  refine ⟨hk,d1,?_,(le_div_iff₀ (by positivity : 0 < D^2)).mpr u,?_,?_⟩
  · have h1 : 1 ≤ k^(1/δ+B-2) :=
      Real.one_le_rpow k1 (by linarith [show 0 < 1/δ by positivity])
    exact (le_mul_of_one_le_left (sq_nonneg D) h1).trans u
  · exact (mul_le_mul_of_nonneg_left dle (by positivity : 0 ≤ k*n)).trans light
  · change n^2/(D^2*k^(B-1)) ≤ _
    have hz : z^2 ≤ 4*D^2 := by
      calc
        _ ≤ (2*D)^2 := pow_le_pow_left₀ pz.le dge 2
        _ = _ := by ring
    calc
      _ ≤ 4*(n^2/(z^2*k^(B-1))) := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_left hz (show 0 ≤ n^2*k^(B-1) by positivity)]
      _ = 4*(k*n*z) := by rw [r]
      _ ≤ _ := by linarith only [light]

/-- The exact δ/3 choice in Section 12, with no modification to absorb logarithms. -/
theorem paper_threshold {n B δ : ℝ} (hn : 1 ≤ n) (hB : 3 < B) (hb : B ≤ 6)
    (hd : 0 < δ) (hs : δ < 1/B) (h : 2 ≤ n^(δ/3)) :
    Choice n B δ δ (richness n δ) (degree n B (richness n δ)) := by
  have h1 : B ≤ 1/δ := by
    rw [le_div_iff₀ hd, mul_comm]
    exact ((lt_div_iff₀ (by linarith : 0 < B)).mp hs).le
  exact choose_scales hn hB hb hd hd (by linarith) (by linarith) h

/-- The unused part of the sampling inequality pays for the logarithmic
losses of the sweep construction when B < 6. -/
theorem extra_room {B δ : ℝ} (hB : 3 < B) (hb : B < 6) (hd : 0 < δ) (hs : δ < 1/B) :
    ∃ a : ℝ, δ < a ∧ B/3 ≤ 1/a ∧ 1/δ+B/3-2 ≤ 1/a ∧ saving B δ < saving B a := by
  have h1 : B ≤ 1/δ := by
    rw [le_div_iff₀ hd, mul_comm]
    exact ((lt_div_iff₀ (by linarith : 0 < B)).mp hs).le
  let x := 1/δ+B/3-2
  have px : 0 < x := by unfold x; linarith
  have ha : δ < 1/x := by
    rw [lt_div_iff₀ px, mul_comm, ← lt_div_iff₀ hd]
    unfold x; linarith
  refine ⟨1/x, ha, ?_, ?_, ?_⟩
  · rw [one_div_one_div]; unfold x; linarith
  · rw [one_div_one_div]
  · unfold saving
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ha (by linarith)) (by norm_num)

end RichCircles.Quant
end
