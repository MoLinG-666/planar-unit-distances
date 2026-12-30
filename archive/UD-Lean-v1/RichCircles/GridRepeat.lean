module

public import RichCircles.GridLevel

/-! Repeated endpoints in both experiments of the previously verified walk.
A class pays at most one reciprocal degree even when it is a singleton. -/
@[expose] public section
noncomputable section
namespace RichCircles.Walk.Graph
open Finset
open scoped Classical
variable {P Q L : Type*} [Fintype P] [Fintype Q] (G : Graph P Q)
variable (π : Partition Q)

lemma samePoint (q : Q) (x : P) :
    (G.points q).E (fun y => eqScore x y) = G.toP q x := by
  change (∑ y, G.toP q y * eqScore x y) = _
  rw [sum_eq_single_of_mem x (mem_univ _) (fun y _ h => by simp [eqScore,Ne.symm h])]
  simp [eqScore]

lemma sameCenter (x : P) (q : Q) (he : G.edge x q) :
    (G.group π (x,q)).E (fun b => eqScore q b) =
    (1/G.dx x) / (G.centers x).E (π.ind (π.tag q)) := by
  rw [G.groupEval π x q he,Partition.mean]
  congr 1
  change (∑ b, G.toQ x b * (π.ind (π.tag q) b * eqScore q b)) = _
  rw [sum_eq_single_of_mem q (mem_univ _) (fun b _ h => by simp [eqScore,Ne.symm h])]
  simp [eqScore,toQ,a,he,Partition.ind]

lemma centerRepeat (x : P) :
    (G.centers x).E (fun q => (G.group π (x,q)).E (fun b => eqScore q b)) ≤
      (π.size : ℝ) / G.dP := by
  let k := G.centers x
  let m := fun a => k.E (π.ind a)
  let F := fun a q => (1/G.dx x / m a) * π.ind a q
  have ha (a) : k.E (F a) ≤ 1/G.dP := by
    unfold F
    rw [k.scale]
    change 1/G.dx x / m a * m a ≤ _
    by_cases h : m a = 0
    · rw [h,mul_zero]; exact div_nonneg zero_le_one G.posP.le
    rw [div_mul_cancel₀ _ h]
    exact one_div_le_one_div_of_le G.posP (G.dx_low x)
  have he : k.E (fun q => (G.group π (x,q)).E (fun b => eqScore q b)) =
      k.E (fun q => ∑ a, F a q) := by
    change (∑ q, G.toQ x q * _) = ∑ q, G.toQ x q * _
    apply sum_congr rfl
    intro q _
    by_cases h : G.edge x q
    · rw [G.sameCenter π x q h]
      simp [F,Partition.ind,mul_ite,m,k]
    · simp [toQ,a,h]
  rw [he,k.sum univ F]
  have hs := sum_le_sum (s := univ) (fun a _ => ha a)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,mul_one] at hs
  exact hs

variable [Nonempty P]

lemma firstWeighted (H : Q → ℝ) (hh : ∀ q, 0 ≤ H q) :
    G.inc.E (fun e => H e.2 * (G.points e.2).E (fun y => eqScore e.1 y)) ≤
      1/G.dQ * G.κ.E H := by
  rw [G.byCenter,← G.κ.scale]
  apply G.κ.mono
  intro q
  apply Law.le
  intro x
  rw [G.samePoint,mul_comm]
  exact mul_le_mul_of_nonneg_right (G.toP_le _ _) (hh q)

lemma secondWeighted (H : P → ℝ) (hh : ∀ x, 0 ≤ H x) :
    G.inc.E (fun e => H e.1 * (G.group π e).E (fun b => eqScore e.2 b)) ≤
      (π.size : ℝ)/G.dP * G.μ.E H := by
  rw [← G.μ.scale]
  apply G.μ.mono
  intro x
  dsimp only
  rw [Law.scale,mul_comm]
  exact mul_le_mul_of_nonneg_right (G.centerRepeat π x) (hh x)

lemma groupMarginal (f : P → Q → ℝ) (hf : ∀ x q, |f x q| ≤ 1) :
    G.inc.E (fun e => (G.group π e).E (f e.1)) = G.inc.E (fun e => f e.1 e.2) := by
  apply G.μ.congr
  intro x
  have h := π.drawZero (G.centers x) (f x) (hf x) (fun _ => 1)
  simp only [one_mul,Law.sub,sub_eq_zero] at h
  exact h.symm

end RichCircles.Walk.Graph
end
