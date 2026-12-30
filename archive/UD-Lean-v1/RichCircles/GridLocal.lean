module

public import RichCircles.GridMark
public import RichCircles.GridPlace

/-! Local double agreement, the cost of repeats and the small-set tail bound. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts
open scoped Classical

def coeff (H : ℝ) := 100 * H^4

/-- At each grid, edge and outer agreements, opposite bits and the
first-experiment marking data. The two square estimates are lower bounds
on the difference between outer and edge agreements. -/
structure Pairs (H δ f ι Z : ℝ) where
  D : ℝ
  D₁ : ℝ
  Z₁ : ℝ
  r : ℝ
  c : ℝ
  a : ℝ
  b : ℝ
  edge : 1-ι ≤ a+b
  row : -4*δ ≤ r-a
  col : -4*δ ≤ c-b
  opposite : D ≤ Z+1-r-c+2*ι
  firstD : D₁ ≤ 2*D
  firstZ : Z₁ ≤ 2*Z
  pos : 0 ≤ Z₁
  marking : Mark H f ι D₁ Z₁

theorem Pairs.bound {H δ f ι Z : ℝ} (m : Pairs H δ f ι Z) (hH : 1 ≤ H)
    (hd : 0 ≤ δ) (hf : f ≤ 1/2) (hi : 0 ≤ ι) : f ≤ coeff H*(Z+ι+δ) := by
  refine (m.marking.detect hH hi m.pos hf).trans ?_
  unfold coeff
  have h : m.D₁ + m.Z₁ + ι ≤ 25*(Z+ι+δ) := by
    linarith only [m.edge,m.row,m.col,m.opposite,m.firstD,m.firstZ,m.pos,hi,hd]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 4*H^4 by positivity)]

/-- Pointwise check used for the opposite-bit estimate. -/
theorem oppositePath (r c r' c' u v y y' : Prop)
    (rc : r → ¬r' → ¬u) (cr : ¬r → r' → ¬u)
    (cc : c → ¬c' → ¬v) (dc : ¬c → c' → ¬v) :
    bit (¬(y ↔ y')) ≤ bit (u ∧ v)+1-bit u-bit v +
      bit (¬((r ↔ y) ∧ (c ↔ ¬y))) + bit (¬((r' ↔ y') ∧ (c' ↔ ¬y'))) := by
  have hn : 0 ≤ bit (u ∧ v)+1-bit u-bit v := by
    by_cases h : u <;> by_cases k : v <;> norm_num [bit,h,k]
  by_cases a : (r ↔ y) ∧ (c ↔ ¬y)
  · by_cases b : (r' ↔ y') ∧ (c' ↔ ¬y')
    · by_cases w : y ↔ y'
      · rw [bit_not (not_not.mpr w)]
        exact add_nonneg (add_nonneg hn (bit_nn _)) (bit_nn _)
      · have hu : ¬u := by by_cases h : y <;> grind
        have hv : ¬v := by by_cases h : y <;> grind
        simp only [bit_of w,bit_not hu,bit_not hv,sub_zero]
        linarith only [bit_nn (u ∧ v),bit_nn (¬((r ↔ y) ∧ (c ↔ ¬y))),
          bit_nn (¬((r' ↔ y') ∧ (c' ↔ ¬y')))]
    · rw [bit_of b]
      exact (bit_le _).trans (le_add_of_nonneg_left (add_nonneg hn (bit_nn _)))
  · rw [bit_of a]
    exact (bit_le _).trans ((le_add_of_nonneg_left hn).trans (le_add_of_nonneg_right (bit_nn _)))

/-- For the majority label let i,j,k indicate misses at outer, middle,
outer vertices. The linear part cancels in the equal mixture. -/
theorem missPath (i j k : Prop) (a b c : ℝ) (ha : a ≤ 1-bit i-bit j+2*bit i*bit j)
    (hb : b ≤ 1-bit j-bit k+2*bit j*bit k) (hc : 1-bit i-bit k ≤ c) :
    bit j - (bit i+bit k)/2 - bit i*bit j - bit j*bit k ≤ c - (a+b)/2 := by
  linarith

/-- Input l is the sum of the two missed masses, w is their joint mass.
The two probability bounds use only the selected majority coordinate. -/
structure Miss (H η τ ρ f ι d : ℝ) where
  l : ℝ
  w : ℝ
  agree : l ≤ H*(f+ι)
  joint : w ≤ l
  small : l ≤ 2*H*τ → w ≤ η*l
  linear : -2*w - ρ*l ≤ d

theorem Miss.bound {H η τ ρ f ι d : ℝ} (m : Miss H η τ ρ f ι d)
    (hH : 1 ≤ H) (he : 0 ≤ η) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1)
    (hf : 0 ≤ f) (ht : f ≤ τ) (hi : 0 ≤ ι) :
    -(4*η+2*ρ)*H*f - 6*H*ι ≤ d := by
  have h0 : 0 ≤ H := by linarith
  by_cases h : ι ≤ f
  · have hl : m.l ≤ 2*H*f := by
      linarith only [m.agree,mul_le_mul_of_nonneg_left h h0]
    have hw := m.small (hl.trans (mul_le_mul_of_nonneg_left ht (by positivity)))
    linarith only [m.linear,hw,mul_le_mul_of_nonneg_left hl he,
      mul_le_mul_of_nonneg_left hl hr,mul_nonneg h0 hi]
  · have hl : m.l ≤ 2*H*ι := by
      linarith only [m.agree,mul_le_mul_of_nonneg_left (le_of_not_ge h) h0]
    linarith only [m.linear,m.joint,hl,mul_le_mul_of_nonneg_left hl hr,
      mul_le_mul_of_nonneg_right hr' (show 0 ≤ 2*H*ι by positivity),
      show 0 ≤ (4*η+2*ρ)*H*f by positivity]

end RichCircles.Cuts
end
