module

public import RichCircles.GridSum

/-! Average over distinct paths before choosing a cut. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts
variable {X : Type*}

structure Place (X : Type*) where
  law : Mass X
  subprob : law.total ≤ 1
  jump : X → Jump
  k : Kernel
  L : ℝ
  R : ℝ
  ordered : L ≤ R
  cap : ℝ
  cap0 : 0 ≤ cap
  tail0 : 0 ≤ k.tail
  bound : ∀ i, (jump i).c + 4*k.cost ≤ cap

namespace Place
variable (p : Place X)
def center (s : ℝ) := p.L ≤ s ∧ s ≤ p.R
def base := p.law.E fun i => (p.jump i).base
def score (t : ℝ) := p.law.E fun i => (p.jump i).score p.k t
def gain (t : ℝ) := p.law.E fun i => (p.jump i).gain t
def bad (i : X) := bit (¬(p.L + p.k.width ≤ (p.jump i).a ∧
  p.L + p.k.width ≤ (p.jump i).b ∧ (p.jump i).a + p.k.width ≤ p.R ∧
  (p.jump i).b + p.k.width ≤ p.R))
def endCost := 2*p.k.tail + p.cap * p.law.E p.bad

lemma gain_nn (t : ℝ) : 0 ≤ p.gain t :=
  p.law.nn (fun _ => le_max_left _ _)

/-- Uniform for all real t. No union bound and no grid-dependent term. -/
theorem upper (t : ℝ) : p.score t + p.gain t ≤ p.base + p.cap := by
  unfold score gain base
  rw [← p.law.add]
  calc
    _ ≤ p.law.E (fun i => (p.jump i).base + p.cap) :=
      p.law.mono fun i => ((p.jump i).uniform p.k t).trans (by linarith only [p.bound i])
    _ ≤ _ := by
      rw [p.law.add,p.law.const]
      exact add_le_add_right (mul_le_of_le_one_right p.cap0 p.subprob) _

theorem extreme (t : ℝ) (ht : t = p.L ∨ t = p.R) : p.score t ≤ p.base + p.endCost := by
  have he (i : X) : (p.jump i).score p.k t ≤ (p.jump i).base +
      2*p.k.tail + p.cap * p.bad i := by
    unfold bad
    by_cases h : p.L+p.k.width ≤ (p.jump i).a ∧ p.L+p.k.width ≤ (p.jump i).b ∧
        (p.jump i).a+p.k.width ≤ p.R ∧ (p.jump i).b+p.k.width ≤ p.R
    · rw [bit_not (not_not.mpr h),mul_zero,add_zero]
      rcases ht with rfl|rfl
      · exact (p.jump i).left _ _ h.1 h.2.1
      · exact (p.jump i).right _ _ h.2.2.1 h.2.2.2
    · rw [bit_of h,mul_one]
      have h0 : 0 ≤ (p.jump i).gain t := le_max_left _ _
      linarith only [h0,(p.jump i).uniform p.k t,p.bound i,p.tail0]
  have h := p.law.mono he
  rw [p.law.add,p.law.add,p.law.const,p.law.mul] at h
  unfold score base endCost
  linarith only [h,mul_le_of_le_one_right (show 0 ≤ 2*p.k.tail by linarith [p.tail0]) p.subprob]

lemma bad_edges (τ : ℝ) (q : ℝ → Prop)
    (hi : ∀ x, ¬q x → p.L+p.k.width ≤ x ∧ x+p.k.width ≤ p.R)
    (ha : p.law.E (fun i => bit (q (p.jump i).a)) ≤ 2*τ)
    (hb : p.law.E (fun i => bit (q (p.jump i).b)) ≤ 2*τ) :
    p.endCost ≤ 2*p.k.tail + p.cap*(4*τ) := by
  have h : p.law.E p.bad ≤ p.law.E (fun i => bit (q (p.jump i).a) + bit (q (p.jump i).b)) := by
    apply p.law.mono
    intro i
    by_cases a : q (p.jump i).a
    · rw [bit_of a]; exact (bit_le _).trans (le_add_of_nonneg_right (bit_nn _))
    by_cases b : q (p.jump i).b
    · rw [bit_of b]; exact (bit_le _).trans (le_add_of_nonneg_left (bit_nn _))
    have hg := And.intro (hi _ a).1 (And.intro (hi _ b).1 (And.intro (hi _ a).2 (hi _ b).2))
    unfold bad
    rw [bit_not (not_not.mpr hg)]
    exact add_nonneg (bit_nn _) (bit_nn _)
  rw [p.law.add] at h
  unfold endCost
  exact add_le_add_right (mul_le_mul_of_nonneg_left (by linarith) p.cap0) _
end Place
end RichCircles.Cuts
end
