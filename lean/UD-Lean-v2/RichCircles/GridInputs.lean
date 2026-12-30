module

public import RichCircles.GridPaths
public import RichCircles.GridLimit
public import RichCircles.GridOrders
public import RichCircles.GridMismatch

/-! Numeric connections to the graph small-set estimate and the two
bands of ordinary square discrepancies. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts
open Filter Topology Finset

def modulus (C γ d t : ℝ) := C*(t^γ+d)

lemma smallSet {C γ d t l w b : ℝ} (hc : 0 ≤ C) (hg : 0 ≤ γ) (hd : 0 ≤ d)
    (hl : 0 ≤ l) (ht : l ≤ t) (hb : b ≤ l)
    (h : w ≤ C*(l^((1:ℝ)+γ) + d*b)) : w ≤ modulus C γ d t * l := by
  rw [Real.rpow_add_of_nonneg hl zero_le_one hg,Real.rpow_one] at h
  have he := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl ht hg) hl
  have ha := mul_le_mul_of_nonneg_left hb hd
  unfold modulus
  linarith only [h,mul_le_mul_of_nonneg_left he hc,mul_le_mul_of_nonneg_left ha hc]

theorem modulusLimit {C γ H : ℝ} {d τ : ℕ → ℝ} (hg : 0 < γ)
    (hd : Tendsto d atTop (𝓝 0)) (ht : Tendsto τ atTop (𝓝 0)) :
    Tendsto (fun n => modulus C γ (d n) (2*H*τ n)) atTop (𝓝 0) := by
  simpa only [modulus,mul_zero,Real.zero_rpow hg.ne',zero_add] using
    ((((ht.const_mul (2*H)).rpow_const (Or.inr hg.le)).add hd).const_mul C)

theorem paddingBound {τ : ℝ} (ht : 0 < τ) : τ*Real.log (1/τ) ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (one_div_pos.mpr ht)) ht.le
  rw [mul_sub,mul_one_div_cancel ht.ne',mul_one] at h
  linarith

namespace Cloud
variable (c : Cloud)
def dr (q : c.Q) (j : ℕ) := cell c.ν c.row j - cell (c.points q) (c.rowP q) j
def dc (q : c.Q) (j : ℕ) := cell c.ν c.col j - cell (c.points q) (c.colP q) j
def gap (z w : Finset ℕ) (q : c.Q) :=
  (∑ j ∈ z, c.dr q j ^ 2) + (∑ j ∈ w, c.dc q j ^ 2)

lemma gap0 (z w : Finset ℕ) (q : c.Q) : 0 ≤ c.gap z w q :=
  add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

def sample (z w : Finset ℕ)
    (hz : ∀ q j, j ∉ z → c.dr q j = 0)
    (hw : ∀ q j, j ∉ w → c.dc q j = 0)
    {K : ℝ} (hk : 1 ≤ K) (ha : (c.A.card : ℝ) ≤ K) (hb : (c.B.card : ℝ) ≤ K)
    (hd : (c.disk.card : ℝ) ≤ K) : Sample K where
  toCloud := c
  k1 := hk
  ka := ha
  kb := hb
  kd := hd
  e q := Real.sqrt (c.gap z w q)
  en _ := Real.sqrt_nonneg _
  tr q j := by
    change c.dr q j ≤ _
    apply Real.le_sqrt_of_sq_le
    by_cases h : j ∈ z
    · exact (single_le_sum (f := fun i => c.dr q i ^ 2) (fun _ _ => sq_nonneg _) h).trans
        (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))
    · rw [hz q j h,zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact c.gap0 z w q
  tc q j := by
    change c.dc q j ≤ _
    apply Real.le_sqrt_of_sq_le
    by_cases h : j ∈ w
    · exact (single_le_sum (f := fun i => c.dc q i ^ 2) (fun _ _ => sq_nonneg _) h).trans
        (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _))
    · rw [hw q j h,zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact c.gap0 z w q

theorem sampleCost (z w : Finset ℕ)
    (hz : ∀ q j, j ∉ z → c.dr q j = 0)
    (hw : ∀ q j, j ∉ w → c.dc q j = 0)
    {K : ℝ} (hk : 1 ≤ K) (ha : (c.A.card : ℝ) ≤ K) (hb : (c.B.card : ℝ) ≤ K)
    (hd : (c.disk.card : ℝ) ≤ K) :
    (c.sample z w hz hw hk ha hb hd).cost = c.ν.E (c.gap z w) :=
  c.ν.cong fun q => Real.sq_sqrt (c.gap0 z w q)
end Cloud
end RichCircles.Cuts
end
