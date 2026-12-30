module
public import PlaceWeights

/-! Finite distributions, including atoms and points of weight zero. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts
open MeasureTheory Finset
open scoped Classical
variable {X Y : Type*}

def Mass.push (p : Mass X) (d : X → Y) : Mass Y where
  set := p.set.image d
  w y := ∑ i ∈ p.set with d i = y, p.w i
  pos _ := sum_nonneg fun i _ => p.pos i

theorem Mass.push_E (p : Mass X) (d : X → Y) (f : Y → ℝ) :
    (p.push d).E f = p.E (fun i => f (d i)) := by
  unfold E push
  dsimp
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (s := p.set) (t := p.set.image d)
    (g := d) (fun i hi => mem_image_of_mem _ hi) (fun i => p.w i * f (d i)))
  apply sum_congr rfl
  intro y _
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem Mass.push_total (p : Mass X) (d : X → Y) : (p.push d).total = p.total :=
  p.push_E d (fun _ => 1)

namespace Arithmetic
def cdf (p : Mass ℝ) (s : ℝ) := p.E (fun x => bit (x ≤ s))
def above (p : Mass ℝ) (s : ℝ) := p.E (fun x => bit (s < x))
def minority (p : Mass ℝ) (s : ℝ) := min (above p s) (cdf p s)

lemma bitMono {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  by_cases hp : p
  · rw [bit_of hp,bit_of (h hp)]
  · rw [bit_not hp]; exact bit_nn _

variable {p : Mass ℝ} (unit : p.total = 1)
lemma increasing (p : Mass ℝ) : Monotone (cdf p) :=
  fun _ _ h => p.mono fun _ => bitMono fun hi => hi.trans h

lemma minority0 (p : Mass ℝ) (s : ℝ) : 0 ≤ minority p s :=
  le_min (p.nn fun _ => bit_nn _) (p.nn fun _ => bit_nn _)

include unit in
lemma complement (s : ℝ) : above p s + cdf p s = 1 := by
  unfold above cdf
  rw [← p.add,← unit]
  apply p.cong
  intro x
  rcases lt_or_ge s x with h|h
  · rw [bit_of h,bit_not (not_le.mpr h),add_zero]
  · rw [bit_not (not_lt.mpr h),bit_of h,zero_add]

include unit in
lemma minorityHalf (s : ℝ) : minority p s ≤ 1/2 := by
  unfold minority
  rcases le_total (above p s) (cdf p s) with h|h
  · rw [min_eq_left h]; linarith only [h,complement unit s]
  · rw [min_eq_right h]; linarith only [h,complement unit s]

/- The first crossing works for both weak and strict tests on the CDF. -/
include unit in
theorem crossing (P : ℝ → Prop) (z : ¬P 0) (o : P 1)
    (up : ∀ {a b}, a ≤ b → P a → P b) :
    ∃ a : ℝ, (∀ s, P (cdf p s) ↔ a ≤ s) ∧ ¬P (p.E fun x => bit (x < a)) := by
  have ne : p.set.Nonempty := by
    by_contra hn
    simp [Mass.total, Mass.E,not_nonempty_iff_eq_empty.mp hn] at unit
  let A := p.set.filter (fun x => P (cdf p x))
  have an : A.Nonempty := by
    refine ⟨p.set.max' ne, mem_filter.mpr ⟨p.set.max'_mem ne,?_⟩⟩
    have he : cdf p (p.set.max' ne) = p.total := by
      apply sum_congr rfl
      intro i hi
      simp only [bit_of (le_max' p.set i hi)]
    rwa [he,unit]
  let a := A.min' an
  have ha : P (cdf p a) := (mem_filter.mp (A.min'_mem an)).2
  have left : ¬P (p.E fun x => bit (x < a)) := by
    intro h
    let B := p.set.filter (fun x => x < a)
    by_cases bn : B.Nonempty
    · let b := B.max' bn
      have bh : b ∈ p.set ∧ b < a := mem_filter.mp (B.max'_mem bn)
      have le : p.E (fun x => bit (x < a)) ≤ cdf p b := by
        apply sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left
          (bitMono fun hia => le_max' B i (mem_filter.mpr ⟨hi,hia⟩)) (p.pos _)
      exact bh.2.not_ge (min'_le A b (mem_filter.mpr ⟨bh.1,up le h⟩))
    · have he : p.E (fun x => bit (x < a)) = 0 := by
        apply sum_eq_zero
        intro i hi
        have hn : ¬i < a := fun h => bn ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
        simp only [bit_not hn,mul_zero]
      exact z (he ▸ h)
  refine ⟨a,fun s => ⟨fun h => ?_,fun hs => up (increasing p hs) ha⟩,left⟩
  by_contra! hs
  exact left (up (p.mono fun _ => bitMono fun h' => lt_of_le_of_lt h' hs) h)

structure Core (p : Mass ℝ) (τ : ℝ) where
  L : ℝ
  m : ℝ
  R : ℝ
  lm : L ≤ m
  mr : m ≤ R
  median : ∀ s, 1/2 ≤ cdf p s ↔ m ≤ s
  lower : p.E (fun a => bit (a < L)) < τ
  upper : above p R < τ
  exactSet : ∀ s, τ ≤ minority p s ↔ L ≤ s ∧ s < R

variable {τ : ℝ}
include unit in
theorem coreExists (hp : 0 < τ) (ht : τ ≤ 1/2) : Nonempty (Core p τ) := by
  obtain ⟨L,hl,pl⟩ := crossing unit (fun x => τ ≤ x) (not_le.mpr hp)
    (by linarith only [ht]) (fun h k => k.trans h)
  obtain ⟨m,hm,_⟩ := crossing unit (fun x => 1/2 ≤ x) (by norm_num)
    (by norm_num) (fun h k => k.trans h)
  obtain ⟨R,hr,_⟩ := crossing unit (fun x => 1-τ < x) (by linarith only [ht])
    (by linarith only [hp]) (fun h k => lt_of_lt_of_le k h)
  have hh := (hr R).mpr le_rfl
  refine ⟨L,m,R,(hl m).mp (ht.trans ((hm m).mpr le_rfl)),
    (hm R).mp (by linarith only [hh,ht]),hm,lt_of_not_ge pl,
    by linarith only [hh,complement unit R],?_⟩
  intro s
  have h : τ ≤ above p s ↔ s < R := by
    rw [← not_le,← hr]
    constructor <;> intro hi <;> linarith only [hi,complement unit s]
  rw [minority,le_min_iff,h,hl,and_comm]
end Arithmetic
end RichCircles.Cuts
end
