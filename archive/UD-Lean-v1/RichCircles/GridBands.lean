module

public import RichCircles.GridGrowth
public import RichCircles.GridTotal

/-! Average over complex places, groups and the two grid bands.
Only the marginal first moment and the two marginal square costs enter. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts
open Finset
open scoped Classical
variable {K M : ℝ} {V X : Type*}

structure Band (K M : ℝ) extends Sample K where
  deviation : Q → ℝ
  pos : ∀ q, 0 ≤ deviation q
  annulusZ : ∀ q, deviation q ≤ 8*M → row q ∈ A
  annulusW : ∀ q, deviation q ≤ 8*M → col q ∈ B

namespace Band
variable (b : Band K M)
def mean := b.ν.E b.deviation

theorem one (hm : 0 < M) :
    2*M ≤ b.mean + 2*M*Sample.constant K ^ 2 * b.cost := by
  have hc : 0 ≤ b.cost := b.ν.nn (fun _ => sq_nonneg _)
  have hn : 0 ≤ b.mean := b.ν.nn b.pos
  rcases le_total (2*M) b.mean with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have aux (f : b.Q → ℕ) (s : Finset ℕ) (hs : ∀ q, b.deviation q ≤ 8*M → f q ∈ s) :
      3/4 ≤ cells b.ν f s := by
    have pt (q : b.Q) : 8*M ≤ b.deviation q + 8*M * bit (f q ∈ s) := by
      by_cases hp : b.deviation q ≤ 8*M
      · rw [bit_of (hs q hp),mul_one]; linarith only [b.pos q]
      · exact (le_of_not_ge hp).trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (bit_nn _)))
    have hh := b.ν.mono (f := fun _ => 8*M) pt
    rw [b.ν.const,b.unit,b.ν.add,b.ν.mul] at hh
    unfold mean at h
    unfold cells
    apply le_of_mul_le_mul_left _ (show 0 < 8*M by positivity)
    linarith only [hh,h]
  have obs := b.obstruction (aux b.row b.A b.annulusZ) (aux b.col b.B b.annulusW)
  linarith only [hn,mul_le_mul_of_nonneg_left obs hm.le]
end Band

/-- Finite list of weighted outcomes, e.g. after retaining just the two
finite labellings at each group. The factor 2 allows unit-normalization
of a band of length log 2. -/
structure Bands (a : System V X) (K M : ℝ) where
  I : Type
  mass : Mass I
  unit : mass.total = 1
  data : I → Band K M
  first : mass.E (fun i => (data i).mean) ≤ a.S
  second : mass.E (fun i => (data i).cost) ≤ 2*a.energy

theorem Bands.force {a : System V X} (b : Bands a K M) (hm : 0 < M) (hs : a.S ≤ M) :
    1 ≤ 4 * Sample.constant K ^ 2 * a.energy := by
  have h := b.mass.mono (f := fun _ => 2*M) (fun i => (b.data i).one hm)
  rw [b.mass.const,b.unit,b.mass.add,b.mass.mul] at h
  apply le_of_mul_le_mul_left _ hm
  linarith only [h,b.first,hs,mul_le_mul_of_nonneg_left b.second
    (show 0 ≤ 2*M*Sample.constant K ^ 2 by positivity)]

end RichCircles.Cuts
end
