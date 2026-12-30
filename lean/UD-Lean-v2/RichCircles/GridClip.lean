module

public import RichCircles.WalkFamily

/-! Integrated agreement kernels. The only analytic inputs are first and
tail moments of the common logarithmic displacement. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts
open Walk
variable {X : Type*}

/-- The two columns of the comparison have opposite shifts. -/
def clip (law : Law X) (Z : X → ℝ) (t x : ℝ) :=
  law.E fun i => min t (x + Z i)

def spill (h x : ℝ) := max 0 (|x|-h)

theorem clip_le (law : Law X) (Z : X → ℝ) (t x : ℝ) :
    clip law Z t x ≤ t ∧ clip law Z t x ≤ x + law.E Z := by
  refine ⟨law.le fun _ => min_le_left _ _, ?_⟩
  have he := law.mono (f := fun i => min t (x + Z i)) (g := fun i => x + Z i)
    (fun _ => min_le_right _ _)
  rwa [law.add,law.const] at he

theorem clip_near (law : Law X) (Z : X → ℝ) (t x : ℝ) :
    |clip law Z t x - min t x| ≤ law.E (fun i => |Z i|) := by
  have a : clip law Z t x ≤ law.E (fun i => min t x + |Z i|) := by
    apply law.mono
    intro i
    rcases le_total t x with h|h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (abs_nonneg _))
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (add_le_add_right (le_abs_self _) _)
  have b : law.E (fun i => min t x - |Z i|) ≤ clip law Z t x := by
    apply law.mono
    intro i
    exact le_min (by linarith [min_le_left t x,abs_nonneg (Z i)])
      (by linarith [min_le_right t x,neg_abs_le (Z i)])
  rw [law.add,law.const] at a
  rw [law.sub,law.const] at b
  rw [abs_le]
  constructor <;> linarith

theorem clip_left (law : Law X) (Z : X → ℝ) {h t x : ℝ} (hd : t+h ≤ x) :
    t - law.E (fun i => spill h (Z i)) ≤ clip law Z t x := by
  have he : law.E (fun i => t - spill h (Z i)) ≤ clip law Z t x := by
    apply law.mono
    intro i
    unfold spill
    exact le_min (by linarith [le_max_left 0 (|Z i|-h)])
      (by linarith [le_max_right 0 (|Z i|-h),neg_abs_le (Z i)])
  rwa [law.sub,law.const] at he

theorem clip_right (law : Law X) (Z : X → ℝ) {h t x : ℝ} (hd : x+h ≤ t) :
    x + law.E Z - law.E (fun i => spill h (Z i)) ≤ clip law Z t x := by
  have he : law.E (fun i => x + Z i - spill h (Z i)) ≤ clip law Z t x := by
    apply law.mono
    intro i
    unfold spill
    exact le_min (by linarith [le_max_right 0 (|Z i|-h),le_abs_self (Z i)])
      (by linarith [le_max_left 0 (|Z i|-h)])
  rwa [law.sub,law.add,law.const] at he

/-- r and c are the truncated primitives of row and complementary column
agreement. The signed shifts cancel in their sum on the full line. -/
structure Kernel where
  r : ℝ → ℝ → ℝ
  c : ℝ → ℝ → ℝ
  mean : ℝ
  width : ℝ
  cost : ℝ
  tail : ℝ
  rn : ∀ t x, |r t x - min t x| ≤ cost
  cn : ∀ t x, |c t x - min t x| ≤ cost
  ru : ∀ t x, r t x ≤ t ∧ r t x ≤ x + mean
  cu : ∀ t x, c t x ≤ t ∧ c t x ≤ x - mean
  left : ∀ t x, t + width ≤ x → 2*t-2*tail ≤ r t x + c t x
  right : ∀ t x, x + width ≤ t → 2*x-2*tail ≤ r t x + c t x

def kernel (law : Law X) (Z : X → ℝ) (h : ℝ) : Kernel where
  r := clip law Z
  c := clip law (fun i => -Z i)
  mean := law.E Z
  width := h
  cost := law.E fun i => |Z i|
  tail := law.E fun i => spill h (Z i)
  rn := clip_near law Z
  cn t x := by simpa only [abs_neg] using clip_near law (fun i => -Z i) t x
  ru := clip_le law Z
  cu t x := by
    have hh := law.scale (-1) Z
    simp only [neg_one_mul] at hh
    simpa only [hh,sub_eq_add_neg] using clip_le law (fun i => -Z i) t x
  left t x ht := by
    have a := clip_left law Z ht
    have b := clip_left law (fun i => -Z i) ht
    simp only [spill,abs_neg] at a b ⊢
    linarith
  right t x ht := by
    have hh := law.scale (-1) Z
    simp only [neg_one_mul] at hh
    have a := clip_right law Z ht
    have b := clip_right law (fun i => -Z i) ht
    simp only [spill,abs_neg,hh] at a b ⊢
    linarith
end RichCircles.Cuts
end
