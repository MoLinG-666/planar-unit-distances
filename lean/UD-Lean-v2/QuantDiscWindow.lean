module
public import QuantDiscSelect
public import Mathlib.MeasureTheory.Integral.Average

/-! Choosing the square grids in four subintervals of the padded window. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Disc
open Cuts Cuts.GridPatterns MeasureTheory Filter
open Real (log exp)
open scoped Classical

/-- A square grid at a given level with a bound on discrepancy.
Restricting the sum to an arbitrary finite set avoids an infinite alphabet. -/
def atLevel {Q X : Type*} (p : Mass Q) (q : Mass X) (f : Q → ℂ) (g : X → ℂ)
    (s d : ℝ) : Prop :=
  ∃ m u : ℂ, ‖m‖ = exp s / 4 ∧ ∀ t, gap p q (square f m u) (square g m u) t ≤ d

private lemma subwindow {W : Set ℝ} {d : ℝ → ℝ} {a b : ℝ}
    (hp : ∀ s, 0 ≤ d s) (hint : IntegrableOn d W) (h : Set.Icc a b ⊆ W)
    (hl : b-a = log 2) :
    ∃ s ∈ Set.Icc a b, d s ≤ (∫ x in W, d x) / log 2 := by
  have hne : volume (Set.Icc a b) ≠ 0 := by
    rw [Real.volume_Icc,hl]
    exact (ENNReal.ofReal_pos.mpr log_two_pos).ne'
  have hfin : volume (Set.Icc a b) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  obtain ⟨s,hs,hm⟩ := exists_le_setAverage hne hfin (hint.mono_set h)
  refine ⟨s,hs,hm.trans ?_⟩
  have hab : a ≤ b := by linarith only [hl,log_two_pos]
  rw [setAverage_eq, Real.volume_real_Icc_of_le hab, hl, smul_eq_mul, ←div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (setIntegral_mono_set hint (Eventually.of_forall hp)
    (Eventually.of_forall h)) log_two_pos.le

private lemma limits {l : ℝ} (hl : 0.02 ≤ l) (hr : l ≤ 0.08) :
    0 ≤ log (4/l) - log 2 ∧ log (4/l) ≤ 100 := by
  have hp : 0 < l := by linarith
  have b : 2 ≤ 4/l := (le_div_iff₀ hp).mpr (by linarith)
  have c : 4/l ≤ 2^8 := (div_le_iff₀ hp).mpr (by linarith)
  refine ⟨sub_nonneg.mpr (Real.log_le_log (by norm_num) b),?_⟩
  have h := Real.log_le_log (by positivity) c
  rw [Real.log_pow] at h
  norm_num at h
  linarith only [h, Real.log_two_lt_d9]

private lemma mesh {l s : ℝ} (hl : 0 < l) (hs : log (4/l) - log 2 ≤ s)
    (ht : s ≤ log (4/l)) : 1 ≤ 2*l*(exp s/4) ∧ exp s/4*l ≤ 1 := by
  have e := Real.exp_le_exp.mpr hs
  have e' := Real.exp_le_exp.mpr ht
  rw [Real.exp_sub,Real.exp_log (by positivity),Real.exp_log (by norm_num)] at e
  rw [Real.exp_log (by positivity)] at e'
  constructor
  · linarith only [(div_le_iff₀ hl).mp (show 4/l ≤ 2*exp s by linarith only [e])]
  · linarith only [(le_div_iff₀ hl).mp e']

namespace GroupData
variable {Q X : Type*} (G : GroupData Q X)

def order (i : Q) := -log ‖G.c i‖
def padded (W : Set ℝ) (i : Q) : Prop := Set.Icc (G.order i-100) (G.order i+100) ⊆ W

/-- A nonnegative integrable majorant for the two squared discrepancies
in each comparison, on the common window W. -/
structure Window (W : Set ℝ) (d : Q → ℝ → ℝ) : Prop where
  pos : ∀ i s, 0 ≤ d i s
  int : ∀ i, IntegrableOn (d i) W
  row : ∀ i s, s ∈ W → atLevel G.ν (G.p i) G.c (G.z i) s (d i s)
  col : ∀ i s, s ∈ W → atLevel G.ν (G.p i) G.b (G.w i) (-s) (d i s)

private lemma scale_row {Y : Type*} (i : Q) (m u : ℂ) (f : Y → ℂ) :
      square (fun y => f y / G.c i) (m*G.c i) u = square f m u := by
  ext y <;> simp only [square, mul_assoc, mul_div_cancel₀ _ (G.cnz i)]

private lemma row_scale (i j : Q) {s d : ℝ} (hs : atLevel G.ν (G.p j) G.c (G.z j) s d) :
    atLevel G.ν (G.p j) (G.normalize i).c ((G.normalize i).z j) (s-G.order i) d := by
  obtain ⟨m,u,hm,h⟩ := hs
  refine ⟨m*G.c i,u,?_,?_⟩
  · rw [norm_mul, hm, order, sub_neg_eq_add, Real.exp_add,
      Real.exp_log (norm_pos_iff.mpr (G.cnz i))]
    ring
  change ∀ t, gap G.ν (G.p j) (square (fun y => G.c y / G.c i) (m*G.c i) u)
    (square (fun y => G.z j y / G.c i) (m*G.c i) u) t ≤ d
  rw [scale_row G i m u G.c,scale_row G i m u (G.z j)]
  exact h

private lemma scale_col {Y : Type*} (i : Q) (m u : ℂ) (f : Y → ℂ) :
      square (fun y => G.c i * f y) (m/G.c i) u = square f m u := by
  ext y <;> simp only [square, ←mul_assoc, div_mul_cancel₀ _ (G.cnz i)]

private lemma col_scale (i j : Q) {s d : ℝ} (hs : atLevel G.ν (G.p j) G.b (G.w j) (-s) d) :
    atLevel G.ν (G.p j) (G.normalize i).b ((G.normalize i).w j) (G.order i-s) d := by
  obtain ⟨m,u,hm,h⟩ := hs
  refine ⟨m/G.c i,u,?_,?_⟩
  · rw [norm_div, hm, order, show -log ‖G.c i‖-s = -s-log ‖G.c i‖ by ring,
      Real.exp_sub, Real.exp_log (norm_pos_iff.mpr (G.cnz i))]
    ring
  change ∀ t, gap G.ν (G.p j) (square (fun y => G.c i * G.b y) (m/G.c i) u)
    (square (fun y => G.c i * G.w j y) (m/G.c i) u) t ≤ d
  rw [scale_col G i m u G.b,scale_col G i m u (G.w j)]
  exact h

variable {W : Set ℝ} {d : Q → ℝ → ℝ} {i : Q}

lemma row_band (w : G.Window W d) (hi : G.padded W i) (j : Q) {l : ℝ}
    (hl : 0.02 ≤ l) (hr : l ≤ 0.08) :
    band G.ν (G.p j) (G.normalize i).c ((G.normalize i).z j) (∫ s in W, d j s) l := by
  obtain ⟨hL,hR⟩ := limits hl hr
  have h : Set.Icc (G.order i+log (4/l)-log 2) (G.order i+log (4/l)) ⊆ W := by
    apply Set.Subset.trans _ hi
    exact Set.Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨s,⟨ha,hb⟩,hs⟩ := subwindow (w.pos j) (w.int j) h (by ring)
  obtain ⟨m,u,hm,hd⟩ := G.row_scale i j (w.row j s (h ⟨ha,hb⟩))
  have H := mesh (show 0 < l by linarith) (s := s-G.order i) (by linarith) (by linarith)
  rw [←hm] at H
  exact ⟨m,u,H.1,H.2,fun t => (hd t).trans hs⟩

lemma col_band (w : G.Window W d) (hi : G.padded W i) (j : Q) {l : ℝ}
    (hl : 0.02 ≤ l) (hr : l ≤ 0.08) :
    band G.ν (G.p j) (G.normalize i).b ((G.normalize i).w j) (∫ s in W, d j s) l := by
  obtain ⟨hL,hR⟩ := limits hl hr
  have h : Set.Icc (G.order i-log (4/l)) (G.order i-log (4/l)+log 2) ⊆ W := by
    apply Set.Subset.trans _ hi
    exact Set.Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨s,⟨ha,hb⟩,hs⟩ := subwindow (w.pos j) (w.int j) h (by ring)
  obtain ⟨m,u,hm,hd⟩ := G.col_scale i j (w.col j s (h ⟨ha,hb⟩))
  have H := mesh (show 0 < l by linarith) (s := G.order i-s) (by linarith) (by linarith)
  rw [←hm] at H
  exact ⟨m,u,H.1,H.2,fun t => (hd t).trans hs⟩

lemma ready (w : G.Window W d) (hi : G.padded W i) : G.Ready (fun j => ∫ s in W, d j s) i :=
  ⟨G.row_band w hi i (by norm_num) (by norm_num),
   G.col_band w hi i (by norm_num) (by norm_num),
   fun j => G.row_band w hi j (by norm_num) (by norm_num),
   fun j => G.col_band w hi j (by norm_num) (by norm_num)⟩

end GroupData

/-- Lower bound for the integrated discrepancy over a family of groups,
weighted by the chosen infinite place and the group mass. -/
theorem integrated_energy {I : Type*} {Q X : I → Type*} (μ : Mass I) (hμ : μ.total = 1)
    (G : ∀ i, GroupData (Q i) (X i)) (W : I → Set ℝ) (d : ∀ i, Q i → ℝ → ℝ)
    (w : ∀ i, (G i).Window (W i) (d i))
    (ht : μ.E (fun i => prob (G i).ν (fun j => ¬(G i).padded (W i) j)) ≤ 2*tau) :
    7.5/10^10 < μ.E (fun i => (G i).ν.E (fun j => ∫ s in W i, d i j s)) :=
  energy μ hμ G _ (fun i => (G i).padded (W i))
    (fun i j => integral_nonneg (w i |>.pos j)) ht
    (fun i _ _ _ h => (G i).ready (w i) h)

end RichCircles.Quant.Disc
end
