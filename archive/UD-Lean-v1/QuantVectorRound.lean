module
public import QuantVectorStep

/-! Deterministic rounding in place of independent samples. At each step
choose the saved direction with maximal inner product against the residual
plus the next target. This gives exactly the variance bound for the average.
The integer scale is rounded up before this selection. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Vector
open Walk Finset
open scoped Classical RealInnerProductSpace
variable {P Q H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {t : ℝ} {r X : P → H} {D : Finset H}

/-- The deterministic sum uses exactly n entries and may repeat them. -/
lemma approximate (Y e : H) (b : ℝ)
    (support : ∀ w : H, ∃ z : D, ‖z.val‖ ≤ 1 ∧ ⟪w,Y⟫ ≤ b * ⟪w,z.val⟫) (n : ℕ) :
    ∃ f : Fin n → D, ‖e + (n : ℝ) • Y - b • (∑ i, (f i).val)‖^2 ≤ ‖e‖^2 + n * b^2 := by
  induction n with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih
    let u := e + (n : ℝ) • Y - b • (∑ i, (f i).val)
    obtain ⟨z,hz,hm⟩ := support (u + Y)
    have h1 : ‖b • z.val‖^2 ≤ b^2 := by
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
    have hstep : ‖u + Y - b • z.val‖^2 ≤ ‖u‖^2 + b^2 := by
      rw [norm_sub_sq_real,real_inner_smul_right,norm_add_sq_real]
      rw [inner_add_left,real_inner_self_eq_norm_sq] at hm
      linarith only [h1,hm,sq_nonneg ‖Y‖]
    let g : Fin (n+1) → D := Fin.cons z f
    refine ⟨g,?_⟩
    have he : e + ((n+1 : ℕ) : ℝ) • Y - b • (∑ i, (g i).val) = u + Y - b • z.val := by
      simp only [g,u,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,smul_add,
        Nat.cast_succ,add_smul,one_smul]
      abel
    rw [he,Nat.cast_succ]
    change ‖u‖^2 ≤ _ at hf
    linarith only [hf,hstep]

variable [Fintype P] [Fintype Q] (G : Graph P Q)

def radius (r : P → H) (q : Q) := (G.points q).E fun x => ‖r x‖

omit [InnerProductSpace ℝ H] in
lemma radius_nonneg (r : P → H) (q : Q) : 0 ≤ radius G r q :=
  (G.points q).nonneg fun _ => norm_nonneg _

omit [InnerProductSpace ℝ H] in
lemma radius_le (r : P → H) (q : Q) :
    (radius G r q)^2 ≤ (G.points q).E (fun x => ‖r x‖^2) := by
  let a := radius G r q
  have h := (G.points q).mono (f := fun x => (2*a)*‖r x‖)
    (g := fun x => ‖r x‖^2 + a^2) (fun x => by nlinarith [sq_nonneg (‖r x‖ - a)])
  rw [Law.scale,Law.add,Law.const] at h
  change 2*a*a ≤ _ + a^2 at h
  change a^2 ≤ _
  linarith only [h]

lemma support_mean (d : Dictionary r X D t) (ht : 0 < t) (q : Q) {b : ℝ}
    (hb : t * radius G r q ≤ b) (w : H) :
    ∃ z : D, ‖z.val‖ ≤ 1 ∧ ⟪w,mean G r q - mean G X q⟫ ≤ b * ⟪w,z.val⟫ := by
  obtain ⟨z,hz,hm⟩ := exists_max_image D (fun z => ⟪w,z⟫) ⟨0,d.zero⟩
  refine ⟨⟨z,hz⟩,d.unit _ hz,?_⟩
  have ha : 0 ≤ ⟪w,z⟫ := by simpa using hm _ d.zero
  have h := (G.points q).mono (d.dual ht w _ hm)
  rw [Law.right,Law.scale] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb ha)
  refine le_trans (le_of_eq ?_) h
  change _ = ∑ x, G.toP q x * ⟪w,r x - X x⟫
  simp only [mean,inner_sub_right,inner_sum,real_inner_smul_right,mul_sub,sum_sub_distrib]

def code (m : ℕ) (D : Finset H) (g : ℕ) (f : Fin m → D) : H :=
  (m : ℝ)⁻¹ • ((g : ℝ) • (∑ i, (f i).val))

lemma round_mean (d : Dictionary r X D t) (ht : 0 < t) (q : Q) {g m : ℕ}
    (hb : t * radius G r q ≤ g) (hm : 0 < (m : ℝ)) :
    ∃ f : Fin m → D, ‖mean G r q - code m D g f‖^2 ≤
       ‖mean G X q‖^2 + (g : ℝ)^2 / m := by
  obtain ⟨f,hf⟩ := approximate _ ((m:ℝ) • mean G X q) _ (support_mean G d ht q hb) m
  refine ⟨f,?_⟩
  have he : (m : ℝ) • mean G X q + (m : ℝ) • (mean G r q - mean G X q) -
      (g : ℝ) • (∑ i, (f i).val) = (m : ℝ) • (mean G r q - code m D g f) := by
    unfold code
    rw [smul_sub,smul_sub,smul_inv_smul₀ hm.ne']
    abel
  rw [he,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hm,mul_pow,mul_pow] at hf
  apply le_of_mul_le_mul_left _ (pow_pos hm 2)
  exact hf.trans_eq (by field_simp)

variable [Nonempty P]

omit [InnerProductSpace ℝ H] in
lemma radius_energy (r : P → H) : G.κ.E (fun q => radius G r q ^ 2) ≤ energy G r := by
  refine (G.κ.mono (radius_le G r)).trans_eq ?_
  exact (G.transpose (fun x _ => ‖r x‖^2)).trans (G.μ.congr fun x => (G.centers x).const _)

/-- The scale has at most B+1 possible values. Every centre gets a label
from one common finite set of ordered words and integer scales. -/
theorem rounded_list (d : Dictionary r X D t) (ht : 0 < t) {m B : ℕ}
    (hm : (m : ℝ) = t^3) (hB : t*10^31 ≤ (B : ℝ)) (hr : ∀ x, ‖r x‖ ≤ 10^31) :
    ∃ tag : Q → Fin (B+1) × (Fin m → D),
    G.κ.E (fun q => ‖mean G r q - code m D (tag q).1.val (tag q).2‖^2) ≤
      cost G X + 2 * (energy G r / t) + 2/t^3 := by
  let g (q : Q) := ⌈t * radius G r q⌉₊
  have cap (q : Q) : g q < B+1 := Nat.lt_succ_of_le (Nat.ceil_le.mpr
    ((mul_le_mul_of_nonneg_left ((G.points q).le hr) ht.le).trans hB))
  have hm' : 0 < (m : ℝ) := by rw [hm]; positivity
  choose f hf using fun q => round_mean (g := g q) G d ht q (Nat.le_ceil _) hm'
  refine ⟨fun q => (⟨g q,cap q⟩, f q),?_⟩
  have point (q : Q) :
      ‖mean G r q - code m D (g q) (f q)‖^2 ≤
      ‖mean G X q‖^2 + (2/t) * (radius G r q ^ 2) + 2/t^3 := by
    refine (hf q).trans ?_
    rw [hm,add_assoc]
    apply add_le_add le_rfl
    have h0 := mul_nonneg ht.le (radius_nonneg G r q)
    have h1 : (g q : ℝ) ≤ t * radius G r q + 1 := (Nat.ceil_lt_add_one h0).le
    have h2 : (g q : ℝ)^2 ≤ 2 * (t * radius G r q)^2 + 2 := by
      nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2,
        sq_nonneg (t * radius G r q - 1)]
    rw [div_le_iff₀ (by positivity)]
    exact h2.trans_eq (by field_simp)
  have a := G.κ.mono point
  rw [Law.add,Law.add,Law.const,Law.scale] at a
  refine a.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  exact (mul_le_mul_of_nonneg_left (radius_energy G r) (by positivity : 0 ≤ 2/t)).trans_eq
    (by ring)

end RichCircles.Quant.Vector
end
