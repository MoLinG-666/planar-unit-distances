module

public import RichCircles.GridGeometry

/-! A quantitative lower bound from two grids. Averaging the errors
directly avoids selecting a set of good centres. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts
open Finset
open scoped Classical

structure Sample (K : ℝ) extends Cloud where
  k1 : 1 ≤ K
  ka : (A.card : ℝ) ≤ K
  kb : (B.card : ℝ) ≤ K
  kd : (disk.card : ℝ) ≤ K
  e : Q → ℝ
  en : ∀ q, 0 ≤ e q
  tr : ∀ q j, cell ν row j - cell (points q) (rowP q) j ≤ e q
  tc : ∀ q j, cell ν col j - cell (points q) (colP q) j ≤ e q

namespace Sample
variable {K : ℝ} (m : Sample K)
def outside (q : m.Q) := bit (m.col q ∉ m.disk)
def cost := m.ν.E fun q => (m.e q)^2
def constant (K : ℝ) := 4*K^2*(9*K+1)

lemma outsideEq : m.ν.E m.outside + cells m.ν m.col m.disk = 1 := by
  unfold cells
  rw [← m.ν.add]
  calc
    _ = m.ν.E (fun _ => 1) := by
      apply m.ν.cong
      intro q
      by_cases h : m.col q ∈ m.disk <;> simp [outside,bit,h]
    _ = 1 := m.unit

lemma high (a : 3/4 ≤ cells m.ν m.row m.A) (b : 3/4 ≤ cells m.ν m.col m.B) (q : m.Q) :
    m.outside q ≤ 4*K*m.e q := by
  have hk := m.k1
  have hn := m.en q
  by_cases h : m.col q ∈ m.disk
  · unfold outside
    rw [bit_not (not_not.mpr h)]
    have : 0 ≤ K := by linarith
    positivity
  have pair : cells (m.points q) (m.rowP q) m.A + cells (m.points q) (m.colP q) m.B ≤ 1 := by
    unfold cells
    rw [← Mass.add]
    exact ((m.points q).mono fun x => bitEx (m.separated q h x)).trans (m.norm q).le
  have hz := transfer _ _ _ _ _ hn (m.tr q) m.ka
  have hw := transfer _ _ _ _ _ hn (m.tc q) m.kb
  unfold outside
  rw [bit_of h]
  linarith only [pair,hz,hw,a,b]

lemma point (j : ℕ) (q : m.Q) :
    cell m.ν m.row j * bit (m.row q = j) ≤ m.outside q + m.ν.E m.outside + (K+1)*m.e q := by
  have h0 := m.ν.nn (f := m.outside) (fun _ => bit_nn _)
  have he := mul_nonneg (show 0 ≤ K+1 by linarith [m.k1]) (m.en q)
  have hq : 0 ≤ m.outside q := bit_nn _
  by_cases h : m.row q = j
  · subst j
    rw [bit_of rfl,mul_one]
    by_cases w : m.col q ∈ m.disk
    · have h1 : cell (m.points q) (m.rowP q) (m.row q) +
          cells (m.points q) (m.colP q) m.disk ≤ 1 := by
        unfold cell cells
        rw [← Mass.add]
        exact ((m.points q).mono fun x => bitEx (m.disjoint q w x)).trans (m.norm q).le
      linarith only [h1,hq,m.tr q (m.row q),transfer _ _ _ _ _ (m.en q) (m.tc q) m.kd,m.outsideEq]
    · have h1 : cell m.ν m.row (m.row q) ≤ 1 :=
        (m.ν.mono fun _ => bit_le _).trans m.unit.le
      have hh : m.outside q = 1 := bit_of w
      linarith only [hh,h1,h0,he]
  · rw [bit_not h,mul_zero]
    exact add_nonneg (add_nonneg hq h0) he

lemma atom (a : 3/4 ≤ cells m.ν m.row m.A) (b : 3/4 ≤ cells m.ν m.col m.B) (j : ℕ) :
    cell m.ν m.row j ^ 2 ≤ (9*K+1)*m.ν.E m.e := by
  have h := m.ν.mono (m.point j)
  rw [m.ν.mul,m.ν.add,m.ν.add,m.ν.const,m.unit,m.ν.mul] at h
  have h1 := m.ν.mono (m.high a b)
  rw [m.ν.mul] at h1
  change cell m.ν m.row j * cell m.ν m.row j ≤ _ at h
  linarith only [h,h1]

theorem obstruction (a : 3/4 ≤ cells m.ν m.row m.A) (b : 3/4 ≤ cells m.ν m.col m.B) :
    1 ≤ constant K ^ 2 * m.cost := by
  let T := (9*K+1)*m.ν.E m.e
  have k0 : 0 ≤ K := by linarith [m.k1]
  have tn : 0 ≤ T := mul_nonneg (by positivity) (m.ν.nn m.en)
  have hh : (∑ j ∈ m.A, cell m.ν m.row j)^2 ≤ (∑ _j ∈ m.A, (1:ℝ)) * (∑ _j ∈ m.A, T) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun _ _ => zero_le_one
    · exact fun _ _ => tn
    · intro j _; rw [one_mul]; exact m.atom a b j
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,← mul_assoc,← sq] at hh
  rw [cells_sum] at a
  have hh' := hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) m.ka 2) tn)
  have h1 : 1 ≤ constant K*m.ν.E m.e := by
    unfold T at hh'
    unfold constant
    nlinarith only [hh',a]
  have cs := m.ν.cs m.e
  rw [m.unit,one_mul] at cs
  have h2 := pow_le_pow_left₀ zero_le_one h1 2
  rw [one_pow,mul_pow] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left cs (sq_nonneg _))
end Sample
end RichCircles.Cuts
end
