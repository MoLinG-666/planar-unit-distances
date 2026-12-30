module

public import RichCircles.GridQuantile
public import RichCircles.GridBands

/-! All constants in the window bound are independent of the cuts. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts
variable {V X : Type*}

structure Budget (a : System V X) (C : ℝ) where
  b : V → ℝ
  window : ∀ v, Window (a.atV v) (b v)
  total : a.weight.E b ≤ C
  H : a.par.H = C
  widthRule : a.par.δ+a.par.ρ ≤ a.par.τ^2
  small : a.par.τ ≤ 1

namespace Budget
variable {a : System V X} {C : ℝ} (w : Budget a C)
include w

lemma C1 : 1 ≤ C := w.H ▸ a.par.hH
lemma cap : a.cost ≤ C := (a.weight.mono fun v => (w.window v).cap).trans w.total
lemma padding : a.padding ≤ C := (a.weight.mono fun v => (w.window v).diameter).trans w.total
lemma fail : a.failures ≤ C := (a.weight.mono fun v => (w.window v).failure).trans w.total
lemma width : a.par.τ*a.width ≤ a.S + 2*C := by
  have h := a.weight.mono fun v => (w.window v).size
  rw [Mass.mul,Mass.add,Mass.mul] at h
  unfold System.width System.S
  linarith only [h,w.total]
lemma ends : a.edgeCost ≤ 6*a.par.τ*C := by
  have h := a.weight.mono fun v => (w.window v).endCost
  rw [Mass.mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left w.total (by linarith [a.par.ht]))
lemma outside : a.outside ≤ 3*a.par.τ*C := by
  have h := a.weight.mono fun v => (w.window v).outside
  rw [Mass.mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left w.total (by linarith [a.par.ht]))
lemma rate : a.par.δ+a.par.ρ ≤ a.par.τ := by
  exact w.widthRule.trans (by nlinarith only [w.small,a.par.ht])

def error (C τ η : ℝ) := 4*τ + (4*η+2*τ)*C + 8*C*τ + 18*C^2*τ + 6*τ*C

theorem losses :
    a.edgeCost + a.loss ≤ error C a.par.τ a.par.η * (a.S+1) := by
  have hc : 0 ≤ C := by linarith [w.C1]
  have hs := a.S0
  have ht := a.par.ht
  have he := a.par.he
  have hw : 0 ≤ a.width := a.weight.nn fun v => sub_nonneg.mpr (a.atV v).p.ordered
  have cent : a.par.cent * a.width ≤ 4*a.par.τ*(a.S+2*C) := by
    have h1 : a.par.cent ≤ 4*a.par.τ^2 := by
      unfold Params.cent; linarith only [w.widthRule,a.par.hr]
    linarith only [mul_le_mul_of_nonneg_right h1 hw,mul_le_mul_of_nonneg_left w.width ht]
  have tail : a.par.tail * a.outside ≤ 18*C^2*a.par.τ := by
    unfold Params.tail
    rw [w.H]
    linarith only [mul_le_mul_of_nonneg_left w.outside hc]
  have sm : a.par.small*a.S ≤ (4*a.par.η+2*a.par.τ)*C*a.S := by
    unfold Params.small
    rw [w.H]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [w.rate,a.par.hd]) hc) hs
  rw [a.lossEq]
  unfold error
  linarith only [w.ends,cent,tail,sm,ht,show 0 ≤ (4*a.par.η+2*a.par.τ)*C by positivity,
    show 0 ≤ (8*C*a.par.τ+18*C^2*a.par.τ+6*a.par.τ*C)*a.S by positivity]

lemma loss : a.loss ≤ error C a.par.τ a.par.η * (a.S+1) := by
  have h : 0 ≤ a.edgeCost := a.weight.nn fun v =>
    add_nonneg (by linarith [(a.atV v).p.tail0] : 0 ≤ 2*(a.atV v).p.k.tail)
      (mul_nonneg (a.atV v).p.cap0 ((a.atV v).p.law.nn (fun _ => bit_nn _)))
  linarith only [w.losses,h]

theorem uniform (t : V → ℝ) (ht : ∀ v, (a.atV v).p.center (t v)) :
    (1/2)*a.weight.E (fun v => (a.atV v).gap (t v)) +
    a.weight.E (fun v => (a.atV v).p.gain (t v)) ≤
      C + error C a.par.τ a.par.η * (a.S+1) :=
  (a.uniformCuts t ht).trans (add_le_add w.cap w.loss)

theorem extreme : a.energy ≤ 4 * (error C a.par.τ a.par.η * (a.S+1)) :=
  a.both.trans (mul_le_mul_of_nonneg_left w.losses (by norm_num))

theorem double {ε : ℝ} (he : 0 < ε) :
    ε*a.D ≤ (ε*a.par.τ + ε^2)*a.S + ε*C + C +
      error C a.par.τ a.par.η * (a.S+1) := by
  have h1 : a.par.ρ ≤ a.par.τ := by linarith only [w.rate,a.par.hd]
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 he.le) a.S0
  linarith only [a.doubleBound he,h2,mul_le_mul_of_nonneg_left w.padding he.le,w.cap,w.loss]

theorem finalBound :
    a.F ≤ coeff C * (a.D + C + 2*a.par.τ*a.S) := by
  have h1 := a.minority
  rw [w.H] at h1
  apply h1.trans
  apply mul_le_mul_of_nonneg_left _ (by unfold coeff; positivity)
  have hd : a.par.δ ≤ a.par.τ := by linarith only [w.rate,a.par.hr]
  linarith only [w.fail,mul_le_mul_of_nonneg_right hd a.S0]
end Budget
end RichCircles.Cuts
end
