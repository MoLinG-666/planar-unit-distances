module
public import QuantActualGridScores

/-! Weighted control of the negative part of the conditional score.
We use one positive parameter throughout all the integrations. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Neg
open Cuts Walk Cuts.Arithmetic
open scoped Classical
set_option maxHeartbeats 800000

variable {T : Type} (p : Law T)

/-- A consistency failure is paid once per endpoint. -/
structure Pattern (A F : T → Prop) (g : T → T → ℝ) : Prop where
  bounds : ∀ x y, -1 ≤ g x y ∧ g x y ≤ 1
  opposite : ∀ x y, A x → ¬A y → ¬F x → ¬F y → g x y = -1
  same : ∀ x y, ¬A x → ¬A y → ¬F x → ¬F y → 0 ≤ g x y

def low (g : T → T → ℝ) (x : T) := max 0 (-p.E (g x))

variable {A F : T → Prop} {g : T → T → ℝ}

lemma lower_A (h : Pattern A F g) :
    let b := p.E (fun x => bit (A x))
    let a := p.E (fun x => bit (A x) * bit (F x))
    let d := p.E (fun x => bit (¬A x) * bit (F x))
    b*(1-2*b)-2*(1-b)*a-2*b*d ≤ p.E (fun x => bit (A x) * low p g x) := by
  let b := p.E (fun x => bit (A x))
  let d := p.E (fun x => bit (¬A x) * bit (F x))
  have m : p.E (fun x => bit (¬A x)) = 1-b := by
    simp only [Edge.neg, Law.sub,Law.const,b]
  have t : p.E (fun x => bit (A x) * (1-2*b - 2*bit (F x)*(1-b)-2*d)) ≤
      p.E (fun x => bit (A x)*low p g x) := by
    apply p.mono
    intro x
    by_cases ax : A x
    · have u := p.mono (f:=fun y => g x y)
        (g:=fun y => bit (A y) - bit (¬A y) +
          2*bit (F x)*bit (¬A y) + 2*(bit (¬A y)*bit (F y))) (fun y => by
          by_cases ay : A y
          · simpa [bit,ay] using (h.bounds x y).2
          simp only [bit_not ay,bit_of ay]
          by_cases fx : F x
          · rw [bit_of fx]; linarith only [(h.bounds x y).2,bit_nn (F y)]
          rw [bit_not fx]
          by_cases fy : F y
          · rw [bit_of fy]; linarith only [(h.bounds x y).2]
          rw [bit_not fy,h.opposite x y ax ay fx fy]
          norm_num)
      rw [Law.add,Law.add,Law.sub,Law.scale,Law.scale,m] at u
      rw [bit_of ax,one_mul,one_mul]
      apply le_trans _ (le_max_right _ _)
      unfold d b at *
      linarith only [u]
    · rw [bit_not ax,zero_mul,zero_mul]
  have eq (x : T) : bit (A x) * (1-2*b - 2*bit (F x)*(1-b)-2*d) =
      bit (A x)*(1-2*b) - (bit (A x)*bit (F x))*(2*(1-b)) - bit (A x)*(2*d) := by ring
  simp only [eq, Law.sub,Law.right] at t
  unfold b d at t
  dsimp
  linarith only [t]

lemma upper_B (h : Pattern A F g) :
    let b := p.E (fun x => bit (A x))
    let d := p.E (fun x => bit (¬A x) * bit (F x))
    p.E (fun x => bit (¬A x) * low p g x) ≤ b*(1-b)+2*(1-b)*d := by
  let b := p.E (fun x => bit (A x))
  let d := p.E (fun x => bit (¬A x) * bit (F x))
  have m : p.E (fun x => bit (¬A x)) = 1-b := by
    simp only [Edge.neg, Law.sub,Law.const,b]
  have t : p.E (fun x => bit (¬A x) * low p g x) ≤
      p.E (fun x => bit (¬A x) * (b+bit (F x)*(1-b)+d)) := by
    apply p.mono
    intro x
    by_cases ax : A x
    · rw [bit_not (not_not.mpr ax),zero_mul,zero_mul]
    have u := p.mono (f:=fun y => -(1:ℝ)*g x y)
      (g:=fun y => bit (A y) + bit (F x)*bit (¬A y) + bit (¬A y)*bit (F y)) (fun y => by
        by_cases ay : A y
        · simp only [bit_of ay,bit_not (not_not.mpr ay)];linarith only [(h.bounds x y).1]
        simp only [bit_not ay,bit_of ay]
        by_cases fx : F x
        · rw [bit_of fx];linarith only [(h.bounds x y).1,bit_nn (F y)]
        rw [bit_not fx]
        by_cases fy : F y
        · rw [bit_of fy];linarith only [(h.bounds x y).1]
        rw [bit_not fy];linarith only [h.same x y ax ay fx fy])
    rw [Law.scale,neg_one_mul,Law.add,Law.add,Law.scale,m] at u
    rw [bit_of ax,one_mul,one_mul]
    refine max_le ?_ u
    rw [←m]
    exact add_nonneg (add_nonneg (p.nonneg fun _ => bit_nn _)
      (mul_nonneg (bit_nn _) (p.nonneg fun _ => bit_nn _)))
      (p.nonneg fun _ => mul_nonneg (bit_nn _) (bit_nn _))
  simp only [mul_add,←mul_assoc,Law.add,Law.right,m] at t
  dsimp
  unfold b d at t
  linarith only [t]


lemma weighted (h : Pattern A F g) :
    ∃ k : T → ℝ, (∀ x, 0 ≤ k x ∧ k x ≤ 2) ∧
      p.E (fun x => (k x)^2) ≤ 4*p.E (fun x => bit (A x)) ∧
      p.E (low p g) ≤ p.E (fun x => k x * low p g x) + 2*p.E (fun x => bit (F x)) := by
  let b := p.E (fun x => bit (A x))
  have b0 : 0 ≤ b := p.nonneg (fun _ => bit_nn _)
  have n (u : T → ℝ) : 0 ≤ p.E u → p.E u ≤ p.E u + 2*p.E (fun x => bit (F x)) :=
    fun _ => le_add_of_nonneg_right (mul_nonneg (by norm_num) (p.nonneg fun _ => bit_nn _))
  by_cases hb : b ≤ 1/2
  · let k := fun x => (2-b)*bit (A x)+(2*b)*bit (¬A x)
    obtain ⟨a,c⟩ := minority_weights b0 hb
      (p.nonneg fun x => mul_nonneg (bit_nn (A x)) (bit_nn (F x)))
      (p.nonneg fun x => mul_nonneg (bit_nn (¬A x)) (bit_nn (F x)))
      (lower_A p h) (upper_B p h)
    have split₀ (u : T → ℝ) : p.E (fun x => bit (A x) * u x) +
        p.E (fun x => bit (¬A x) * u x) = p.E u := by
      rw [←Law.add]
      apply p.congr
      intro x
      rw [Edge.neg]
      ring
    refine ⟨k,?_,?_,?_⟩
    · intro x
      by_cases ax : A x <;> simp [k,bit,ax] <;> constructor <;> linarith only [b0,hb]
    · have eq : (fun x => k x ^2) = (fun x =>
          bit (A x) * (2-b)^2 + bit (¬A x) * (2*b)^2) := by
        funext x; by_cases ax : A x <;> simp [k,bit,ax]
      have m : p.E (fun x => bit (¬A x)) = 1-b := by
        simp only [Edge.neg,Law.sub,Law.const,b]
      rw [eq,Law.add,Law.right,Law.right,m]
      exact c
    · rw [split₀ (low p g),split₀ (fun x => bit (F x))] at a
      simp only [k,add_mul,mul_assoc,Law.add,Law.scale]
      simpa only [mul_assoc] using a
  · refine ⟨fun _ => 1,fun _ => by norm_num,?_,?_⟩
    · rw [Law.const]
      unfold b at hb
      linarith only [hb]
    · simp only [one_mul]
      exact n _ (p.nonneg fun _ => le_max_left _ _)

lemma young {x y k r d α : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 2) (ha : 0 ≤ α)
    (hr : 0 ≤ r) (hxy : x ≤ y+r) (hy : y^2 ≤ 2*d) :
    α*(k*max 0 x) ≤ (1/2)*k^2 + α^2*d + 2*α*r := by
  have h : max 0 x ≤ |y| + r :=
    max_le (add_nonneg (abs_nonneg _) hr) (hxy.trans (add_le_add_left (le_abs_self y) _))
  have hy' := mul_le_mul_of_nonneg_left hy (sq_nonneg α)
  have t := sq_nonneg (k-α*|y|)
  rw [sub_sq,mul_pow,sq_abs] at t
  linarith only [t,hy',mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hk) ha,
    mul_le_mul_of_nonneg_right hk' (mul_nonneg ha hr)]

lemma block {d r : T → ℝ} {α : ℝ} (h : Pattern A F g) (ha : 0 ≤ α)
    {active : T → Prop}
    (mono : ∀ {f g : T → ℝ}, (∀ x, active x → f x ≤ g x) → p.E f ≤ p.E g)
    (hr : ∀ x, 0 ≤ r x)
    (err : ∀ x, active x → ∃ y : ℝ, -p.E (g x) ≤ y+r x ∧ y^2 ≤ 2*d x) :
    α*p.E (low p g) ≤ 2*p.E (fun x => bit (A x)) + α^2*p.E d +
      2*α*p.E r + 2*α*p.E (fun x => bit (F x)) := by
  obtain ⟨k,hk,k2,s⟩ := weighted p h
  have t := mono (f:=fun x => α*(k x * low p g x))
    (g:=fun x => (1/2)*(k x)^2 + α^2*d x + 2*α*r x) (fun x hx => by
      obtain ⟨y,xy,hy⟩ := err x hx
      exact young (hk x).1 (hk x).2 ha (hr x) xy hy)
  rw [Law.scale,Law.add,Law.add,Law.scale,Law.scale,Law.scale] at t
  linarith only [t,k2,mul_le_mul_of_nonneg_left s ha]

end RichCircles.Quant.Neg
end
