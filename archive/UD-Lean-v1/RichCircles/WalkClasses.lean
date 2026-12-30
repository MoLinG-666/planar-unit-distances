module

public import RichCircles.WalkLaw

/-! Weighted conditional averages on a finite partition. A label can be
unused. Its conditional average is zero and never affects an expectation. -/
@[expose] public section
noncomputable section
namespace RichCircles.Walk
open Finset
open scoped Classical
variable {Q : Type*}

structure Partition (Q : Type*) where
  Label : Type
  [finite : Fintype Label]
  tag : Q → Label

attribute [instance] Partition.finite

namespace Partition
variable (π : Partition Q) (κ : Law Q)

def size := Fintype.card π.Label
def start (Q : Type*) : Partition Q := { Label := Unit, tag := fun _ => () }
def splitBy (bit : Q → Bool) : Partition Q :=
  { Label := π.Label × Bool, tag := fun q => (π.tag q,bit q) }

lemma splitSize (bit : Q → Bool) : (π.splitBy bit).size = π.size * 2 := by
  change Fintype.card (π.Label × Bool) = Fintype.card π.Label * 2
  rw [Fintype.card_prod,Fintype.card_bool]

def ind (a : π.Label) (q : Q) : ℝ := if π.tag q = a then 1 else 0
def mean (f : Q → ℝ) (a : π.Label) :=
  κ.E (fun q => π.ind a q * f q) / κ.E (π.ind a)
def residual (f : Q → ℝ) (q : Q) := f q - π.mean κ f (π.tag q)
def error (f : Q → ℝ) := κ.E (fun q => |π.residual κ f q|)

lemma ind_nn (a : π.Label) (q : Q) : 0 ≤ π.ind a q := by
  unfold ind; split <;> norm_num

lemma ind_pull (a : π.Label) (u : π.Label → ℝ) (q : Q) :
    π.ind a q * u (π.tag q) = π.ind a q * u a := by
  by_cases h : π.tag q = a <;> simp [ind,h]

lemma mean_bound (f : Q → ℝ) (hf : ∀ q, 0 ≤ f q ∧ f q ≤ 1) (a : π.Label) :
    0 ≤ π.mean κ f a ∧ π.mean κ f a ≤ 1 := by
  have hi := κ.nonneg (π.ind_nn a)
  unfold mean
  refine ⟨div_nonneg (κ.nonneg fun q => mul_nonneg (π.ind_nn a q) (hf q).1) hi,?_⟩
  rcases hi.eq_or_lt with hz|hp
  · rw [← hz, div_zero]; norm_num
  · exact (div_le_one hp).mpr (κ.mono fun q =>
      mul_le_of_le_one_right (π.ind_nn a q) (hf q).2)

lemma classZero (f : Q → ℝ) (hf : ∀ q, |f q| ≤ 1) (a : π.Label) :
    κ.E (fun q => π.ind a q * π.residual κ f q) = 0 := by
  simp only [residual,mul_sub,π.ind_pull a (π.mean κ f),Law.sub,Law.right]
  unfold mean
  by_cases hn : κ.E (π.ind a) = 0
  · have hi : κ.E (fun q => π.ind a q * f q) ≤ κ.E (π.ind a) :=
      κ.mono fun q => mul_le_of_le_one_right (π.ind_nn a q) (abs_le.mp (hf q)).2
    have lo : κ.E (fun q => π.ind a q * (-1)) ≤ κ.E (fun q => π.ind a q * f q) :=
      κ.mono fun q => mul_le_mul_of_nonneg_left (abs_le.mp (hf q)).1 (π.ind_nn a q)
    rw [κ.right,hn] at lo
    rw [hn] at hi
    rw [hn,zero_mul]
    linarith
  · rw [mul_div_cancel₀ _ hn,sub_self]

/-- The residual integrates to zero against every class function. -/
theorem orthogonal (f : Q → ℝ) (hf : ∀ q, |f q| ≤ 1) (u : π.Label → ℝ) :
    κ.E (fun q => u (π.tag q) * π.residual κ f q) = 0 := by
  calc
    _ = κ.E (fun q => ∑ a, u a * (π.ind a q * π.residual κ f q)) := by
      apply κ.congr
      intro q
      simp [ind,ite_mul,mul_ite]
    _ = ∑ a, κ.E (fun q => u a * (π.ind a q * π.residual κ f q)) :=
      κ.sum univ (fun a q => u a * (π.ind a q * π.residual κ f q))
    _ = 0 := by simp only [Law.scale, π.classZero κ f hf, mul_zero,sum_const_zero]

def bit (z : Bool) : ℝ := if z then 1 else 0
def bitFun (b : Q → Bool) (q : Q) := bit (b q)
def cut (f : Q → ℝ) (q : Q) : Bool := decide (0 < π.residual κ f q)
def r (b : Q → Bool) := π.residual κ (bitFun b)
def bitValue (b : Q → Bool) (a : π.Label × Bool) :=
  bit a.2 - π.mean κ (bitFun b) a.1

lemma bitBounds (b : Q → Bool) (q : Q) : 0 ≤ bitFun b q ∧ bitFun b q ≤ 1 := by
  simp only [bitFun,bit]
  split <;> norm_num

lemma bitAbs (b : Q → Bool) (q : Q) : |bitFun b q| ≤ 1 :=
  (abs_of_nonneg (bitBounds b q).1).trans_le (bitBounds b q).2

lemma rBound (b : Q → Bool) (q : Q) : |π.r κ b q| ≤ 1 := by
  rw [r,residual,abs_le]
  have hb := bitBounds b q
  have hm := π.mean_bound κ _ (bitBounds b) (π.tag q)
  constructor <;> linarith

lemma bitEval (b : Q → Bool) (q : Q) :
    π.bitValue κ b ((π.splitBy b).tag q) = π.r κ b q := rfl

/-- Exact gain from splitting at the positive part of the residual. -/
theorem cutGain (f : Q → ℝ) (hf : ∀ q, |f q| ≤ 1) :
    2 * κ.E (fun q => π.r κ (π.cut κ f) q * f q) = π.error κ f := by
  let b := π.cut κ f
  let d := π.residual κ f
  have h0 : κ.E d = 0 := by
    simpa [d] using π.orthogonal κ f hf (fun _ => 1)
  have h1 : κ.E (fun q => π.r κ b q * f q) = κ.E (fun q => π.r κ b q * d q) := by
    have he : κ.E (fun q => π.r κ b q * π.mean κ f (π.tag q)) = 0 := by
      simpa only [r,mul_comm] using π.orthogonal κ _ (bitAbs b) (π.mean κ f)
    simp only [d, show ∀ q, π.residual κ f q = f q - π.mean κ f (π.tag q) from fun _ => rfl,
      mul_sub,Law.sub,he,sub_zero]
  have h2 : κ.E (fun q => π.r κ b q * d q) = κ.E (fun q => bitFun b q * d q) := by
    have he : κ.E (fun q => π.mean κ (bitFun b) (π.tag q) * d q) = 0 :=
      π.orthogonal κ f hf _
    change κ.E (fun q => (bitFun b q - π.mean κ (bitFun b) (π.tag q)) * d q) = _
    simp only [sub_mul,Law.sub,he,sub_zero]
  change 2 * κ.E (fun q => π.r κ b q * f q) = κ.E (fun q => |d q|)
  rw [h1,h2,← κ.scale]
  calc
    _ = κ.E (fun q => |d q| + d q) := by
      apply κ.congr
      intro q
      change 2 * (bit (decide (0 < d q)) * d q) = _
      by_cases hz : 0 < d q
      · simp [bit,hz,abs_of_pos hz,two_mul]
      · simp [bit,hz,abs_of_nonpos (le_of_not_gt hz)]
    _ = _ := by rw [κ.add,h0,add_zero]

end Partition
end RichCircles.Walk
end
