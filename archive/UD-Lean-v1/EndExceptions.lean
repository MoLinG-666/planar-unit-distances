module
public import EndCancel

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic.Finish
open MeasureTheory Walk Finset Filter GridPatterns Topology
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {p : Params}
namespace SiteData
open ExpansionData
variable (M : Reduction.Model G) (a : Scale p) (v : Index M.K)

variable (l : Expansion G p)

lemma singleException {T : Type} [Fintype T] (w : T → ℝ)
    (wn : ∀ i, 0 ≤ w i) (ws : ∑ i,w i = 1) {u c : ℝ} (hu : 0 ≤ u)
    (hc : 0 ≤ c) (cap : ∀ i, w i ≤ c) (f g : T → ℝ) (hf : ∀ i, f i ≤ u)
    (hg : ∀ i, 0 ≤ g i)
    (pair : ∀ i j, w i ≠ 0 → w j ≠ 0 → i ≠ j → f i+f j ≤ g i+g j) :
    (Law.weighted w wn ws).E (fun i => max 0 (f i)) ≤ (Law.weighted w wn ws).E g + c*u := by
  change (∑ i,w i * max 0 (f i)) ≤ (∑ i,w i * g i) + c*u
  by_cases h : ∃ i, w i ≠ 0 ∧ g i < f i
  · obtain ⟨i,wi,hi⟩ := h
    have b : (∑ j,w j*max 0 (f j)) ≤ ∑ j, (w j*g j + if j=i then c*u else 0) := by
      apply sum_le_sum
      intro j _
      by_cases e : j=i
      · subst j;rw [ite_eq_left rfl]
        exact (mul_le_mul_of_nonneg_right (cap i) (le_max_left 0 (f i))).trans
          ((mul_le_mul_of_nonneg_left (max_le hu (hf i)) hc).trans
          (le_add_of_nonneg_left (mul_nonneg (wn i) (hg i))))
      rw [ite_eq_right e,add_zero]
      by_cases z : w j = 0
      · simp [z]
      apply mul_le_mul_of_nonneg_left _ (wn j)
      exact max_le (hg _) (by linarith only [pair j i z wi e,hi])
    simpa only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true] using b
  apply le_add_of_le_of_nonneg _ (mul_nonneg hc hu)
  apply sum_le_sum
  intro i _
  by_cases z : w i = 0
  · simp [z]
  exact mul_le_mul_of_nonneg_left (max_le (hg _) (le_of_not_gt (fun h' => h ⟨i,z,h'⟩))) (wn i)

def gap (R : P ⊕ Q → ℝ) (e : P × Q) := R (.inl e.1)-R (.inr e.2)
def loss (G : Graph P Q) := 1/G.dP + 1/G.dQ
def L (R : P ⊕ Q → ℝ) (G : Graph P Q) := G.inc.E fun e => |gap R e|
lemma gapTotal : L (Y M a l) G ≤
    4*G.inc.E (Z M a l)+4*p.H + loss G * G.inc.E (both (Y M a l)) := by
  let R := Y M a l
  let g := fun e => 2*Z M a l e+2*p.H
  have gn (e) : 0 ≤ g e := by unfold g; linarith only [Z0 M a l e,p.hH]
  have point : G.inc.E (fun e => max 0 (gap R e)) ≤
      G.inc.E g + (1/G.dP)*G.inc.E (fun e => R (.inl e.1)) := by
    rw [←Law.scale,←Law.add]
    change G.μ.E _ ≤ G.μ.E _
    apply Law.mono
    intro x
    dsimp only
    rw [Law.add,Law.const]
    have cap (q) : G.toQ x q ≤ 1/G.dP := by
      apply div_le_div₀ (by norm_num) _ G.posP (G.dx_low x)
      unfold Graph.a;split <;> norm_num
    have adj (q) (h : G.toQ x q ≠ 0) : G.edge x q := by
      by_contra t; simp [Graph.toQ,Graph.a,t] at h
    exact singleException _ (G.toQ_nn x) (G.toQ_mass x) (Y0 M a l (.inl x))
      (div_nonneg zero_le_one G.posP.le) cap (fun q => gap R (x,q)) (fun q => g (x,q))
      (fun q => sub_le_self _ (Y0 M a l _)) (fun _ => gn _)
      (fun q r u w n => by unfold gap g R;dsimp;linarith only [atPoint M a l (adj q u) (adj r w) n])
  have center : G.inc.E (fun e => max 0 (-gap R e)) ≤
      G.inc.E g + (1/G.dQ)*G.inc.E (fun e => R (.inr e.2)) := by
    rw [←Law.scale,←Law.add,G.byCenter,G.byCenter]
    apply Law.mono
    intro q
    dsimp only
    rw [Law.add,Law.const]
    have adj (x) (h : G.toP q x ≠ 0) : G.edge x q := by
      by_contra t; simp [Graph.toP,Graph.a,t] at h
    exact singleException _ (G.toP_nn q) (G.toP_mass q) (Y0 M a l (.inr q))
      (div_nonneg zero_le_one G.posQ.le) (G.toP_le q) (fun x => -gap R (x,q)) (fun x => g (x,q))
      (fun x => by rw [gap,neg_sub];exact sub_le_self _ (Y0 M a l _)) (fun _ => gn _)
      (fun x y u w n => by unfold gap g R;dsimp;linarith only [atCenter M a l (adj x u) (adj y w) n])
  have eq (e : P × Q) : |gap R e| = max 0 (gap R e) + max 0 (-gap R e) := by
    rcases le_total 0 (gap R e) with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),abs_of_nonneg h,add_zero]
    · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),abs_of_nonpos h,zero_add]
  change (G.inc.E fun e => |gap R e|) ≤ _ + _ * G.inc.E (both R)
  unfold both; simp only [eq,Law.add,loss]
  simp only [g,Law.add,Law.scale,Law.const] at point center
  linarith only [point,center,
    mul_nonneg (div_nonneg zero_le_one G.posP.le) (G.inc.nonneg fun e => Y0 M a l (.inr e.2)),
    mul_nonneg (div_nonneg zero_le_one G.posQ.le) (G.inc.nonneg fun e => Y0 M a l (.inl e.1))]

end SiteData

end RichCircles.Cuts.Arithmetic.Finish
end
