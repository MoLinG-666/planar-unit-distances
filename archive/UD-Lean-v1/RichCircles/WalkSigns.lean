module

public import RichCircles.WalkScore

/-! Shared signs on a finite alphabet. Flipping one coordinate cancels
every mixed term without any dependence on the number of labels. -/
@[expose] public section
noncomputable section
namespace RichCircles.Walk
open Finset
open scoped Classical
variable {L X : Type*}

def eqScore (a b : L) : ℝ := if a = b then 1 else 0
def pathScore (x y z : L) := eqScore x z - (1/2)*(eqScore x y + eqScore y z)
def sign (z : L → Bool) (a : L) : ℝ := if z a then 1 else -1

lemma signBound (z : L → Bool) (a : L) : |sign z a| ≤ 1 := by
  unfold sign; split <;> norm_num

def signs (L : Type*) [Fintype L] : Law (L → Bool) :=
  Law.weighted (fun _ => (Fintype.card (L → Bool) : ℝ)⁻¹)
    (fun _ => by positivity) (by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀]
      exact_mod_cast Fintype.card_pos.ne')

variable [Fintype L]

lemma signSwap (p : Law X) (f : (L → Bool) → X → ℝ) :
    (signs L).E (fun z => p.E (f z)) = p.E (fun x => (signs L).E (fun z => f z x)) := by
  let w := (Fintype.card (L → Bool) : ℝ)⁻¹
  change (∑ z, w * p.E (f z)) = p.E (fun x => ∑ z, w * f z x)
  rw [p.sum univ (fun z x => w * f z x)]
  simp only [p.scale]

lemma signPair (a b : L) :
    (signs L).E (fun z => sign z a * sign z b) = eqScore a b := by
  by_cases h : a = b
  · subst b
    rw [eqScore,ite_eq_left rfl]
    refine Eq.trans ((signs L).congr (g := fun _ => 1) ?_) ((signs L).const 1)
    intro z
    unfold sign
    split <;> norm_num
  let flip := fun (z : L → Bool) (i : L) => if i = a then !(z i) else z i
  have hi : Function.Involutive flip := by
    intro z
    funext i
    by_cases he : i = a <;> simp [flip,he]
  let w := (Fintype.card (L → Bool) : ℝ)⁻¹
  let f := fun z => w * (sign z a * sign z b)
  have hm (z) : f (flip z) = -f z := by
    have ha : sign (flip z) a = - sign z a := by
      cases hz : z a <;> simp [flip,sign,hz]
    have hb : sign (flip z) b = sign z b := by simp [flip,sign,Ne.symm h]
    simp only [f,ha,hb,neg_mul,mul_neg]
  have he : ∑ z, f (flip z) = ∑ z, f z := Equiv.sum_comp (hi.toPerm flip) f
  simp only [hm,sum_neg_distrib] at he
  rw [eqScore,ite_eq_right h]
  change ∑ z, f z = 0
  linarith

lemma signScore (a b c : L) :
    (signs L).E (fun z => signed (sign z a) (sign z b) (sign z c)) = pathScore a b c := by
  simp only [signed,Law.sub,Law.add,Law.scale,signPair,pathScore]

theorem signSquares (d : L → ℝ) :
    (signs L).E (fun z => (∑ c, sign z c * d c)^2) = ∑ c, (d c)^2 := by
  let F := fun a b (z : L → Bool) => (sign z a * sign z b) * (d a * d b)
  calc
    _ = (signs L).E (fun z => ∑ a, ∑ b, F a b z) := by
      apply (signs L).congr
      intro z
      rw [sq,sum_mul]
      apply sum_congr rfl
      intro a _
      rw [mul_sum]
      exact sum_congr rfl (fun b _ => by unfold F; ring)
    _ = ∑ a, (signs L).E (fun z => ∑ b, F a b z) :=
      (signs L).sum univ (fun a z => ∑ b, F a b z)
    _ = _ := by
      apply sum_congr rfl
      intro a _
      rw [(signs L).sum univ (F a)]
      simp [F,Law.right,signPair,eqScore,ite_mul,sq]

def freq (p : Law X) (f : X → L) (a : L) := p.E (fun x => eqScore (f x) a)

lemma signMean (p : Law X) (f : X → L) (z : L → Bool) :
    p.E (sign z ∘ f) = ∑ a, sign z a * freq p f a := by
  calc
    _ = p.E (fun x => ∑ a, sign z a * eqScore (f x) a) := by
      apply p.congr
      intro x
      simp [eqScore,mul_ite]
    _ = _ := by
      rw [p.sum univ (fun a x => sign z a * eqScore (f x) a)]
      simp only [Law.scale,freq]

end RichCircles.Walk
end
