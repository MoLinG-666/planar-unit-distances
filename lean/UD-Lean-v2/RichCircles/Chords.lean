module

public import RichCircles.ShortRelation
public import RichCircles.Statement

/-! Starting from complex chord equations, find a nonzero relation on the
normalized off-diagonal columns. No assumption about their rank is needed. -/
@[expose] public section
namespace RichCircles
noncomputable section
open Finset
open scoped ComplexConjugate

def dotForm (a : J → ℂ) : (J → ℂ) →ₗ[ℂ] ℂ where
  toFun x := ∑ j, x j * a j
  map_add' x y := by simp [add_mul, sum_add_distrib]
  map_smul' c x := by simp [mul_sum, mul_assoc]

/-- Four moments that suffice to annihilate all chord polynomials. -/
def moments (b : J → ℂ) : (J → ℂ) →ₗ[ℂ] (ℂ × ℂ × ℂ × ℂ) :=
  (dotForm (fun _ => 1)).prod ((dotForm b).prod
    ((dotForm (fun j => conj (b j))).prod (dotForm (fun j => b j * conj (b j)))))

lemma nonzeroKernel {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (T : (J → ℂ) →ₗ[ℂ] V) (hsize : Module.finrank ℂ V < 6) :
    ∃ x, T x = 0 ∧ ∃ j, x j ≠ 0 := by
  by_contra hn
  have inj : Function.Injective T := by
    intro x y he
    funext j
    by_contra hne
    exact hn ⟨x-y, by rw [map_sub,he,sub_self], j, sub_ne_zero.mpr hne⟩
  have hr := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi, Fintype.card_fin] at hr
  exact (not_le_of_gt hsize) hr

def wedge (x y : J → ℂ) (j k : J) := x j * y k - y j * x k

/-- Two annihilators with an explicitly nonzero two-by-two minor. -/
theorem twoForms (b : J → ℂ) :
    ∃ x y, moments b x = 0 ∧ moments b y = 0 ∧ ∃ j k, j ≠ k ∧ wedge x y j k ≠ 0 := by
  obtain ⟨x,hx,j,hj⟩ := nonzeroKernel (moments b) (by simp [Module.finrank_prod])
  let T := (moments b).prod (LinearMap.proj (R := ℂ) (φ := fun _ : J => ℂ) j)
  obtain ⟨y,hy,k,hk⟩ := nonzeroKernel T (by simp [Module.finrank_prod])
  have hy0 : moments b y = 0 := congrArg Prod.fst hy
  have hyj : y j = 0 := congrArg Prod.snd hy
  have hjk : j ≠ k := by rintro rfl; exact hk hyj
  exact ⟨x,y,hx,hy0,j,k,hjk,by simpa [wedge,hyj] using mul_ne_zero hj hk⟩

theorem annihilateChord {b x : J → ℂ} (hx : moments b x = 0) (p : ℂ) :
    ∑ j, x j * (2 - ((dist p (b j) ^ 2 : ℝ) : ℂ)) = 0 := by
  have h1 : ∑ j, x j * 1 = 0 := congrArg Prod.fst hx
  have h2 : ∑ j, x j * b j = 0 := congrArg (fun t => t.2.1) hx
  have h3 : ∑ j, x j * conj (b j) = 0 := congrArg (fun t => t.2.2.1) hx
  have h4 : ∑ j, x j * (b j * conj (b j)) = 0 := congrArg (fun t => t.2.2.2) hx
  calc
    _ = (2 - p * conj p) * (∑ j, x j * 1) + conj p * (∑ j, x j * b j) +
        p * (∑ j, x j * conj (b j)) - (∑ j, x j * (b j * conj (b j))) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub]
      ring
    _ = 0 := by rw [h1,h2,h3,h4]; ring

lemma ratioSum (x y l : J → ℂ) :
    (∑ j, ∑ k, wedge x y j k * (l j / l k)) =
      (∑ j, x j * l j) * (∑ k, y k * (l k)⁻¹) -
      (∑ j, y j * l j) * (∑ k, x k * (l k)⁻¹) := by
  rw [sum_mul, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [wedge, div_eq_mul_inv]
  ring

theorem ratioZero {b x y l : J → ℂ} (hx : moments b x = 0) (hy : moments b y = 0)
    (p : ℂ) (ch : ∀ j, l j + (l j)⁻¹ = 2 - ((dist p (b j) ^ 2 : ℝ) : ℂ)) :
    (∑ j, ∑ k, wedge x y j k * (l j / l k)) = 0 := by
  have aux (z : J → ℂ) (hz : moments b z = 0) :
      (∑ j, z j * (l j)⁻¹) = -(∑ j, z j * l j) := by
    apply eq_neg_of_add_eq_zero_right
    rw [← sum_add_distrib]
    simpa only [← mul_add, ch] using
      (show ∑ j, z j * (l j + (l j)⁻¹) = 0 by simpa only [ch] using annihilateChord hz p)
  rw [ratioSum, aux x hx, aux y hy]
  ring


variable {K I : Type*} [Field K]

/-- The complex chord equations in the original embedding of the number field. -/
def ChordData (φ : K →+* ℂ) (u : I → J → K) (p : I → ℂ) (b : J → ℂ) : Prop :=
  ∀ i j, φ (u i j) + (φ (u i j))⁻¹ = 2 - ((dist (p i) (b j) ^ 2 : ℝ) : ℂ)

/-- The reference row can have arbitrarily large heights. The complex relation
is rescaled before any height bound is applied. -/
theorem chordDependence {φ : K →+* ℂ} {u : I → J → K} {p : I → ℂ} {b : J → ℂ}
    (ch : ChordData φ u p b) {v : J → K} (hv : ∀ j, v j ≠ 0) :
    Dep φ (table u v) offDiag := by
  obtain ⟨x,y,hx,hy,j,k,hjk,hn⟩ := twoForms b
  let c : Col → ℂ := fun q => wedge x y q.1 q.2 * φ (v q.1 / v q.2)
  have outside : ∀ q ∉ offDiag, c q = 0 := by
    rintro ⟨a,b'⟩ ha
    have he : a = b' := by simpa [offDiag] using ha
    subst b'
    simp [c,wedge,mul_comm]
  refine ⟨c, ⟨(j,k),by simp [offDiag,hjk],mul_ne_zero hn
    ((map_ne_zero_iff φ φ.injective).mpr (div_ne_zero (hv j) (hv k)))⟩,?_⟩
  intro i
  rw [restrictSum outside, Fintype.sum_prod_type]
  refine Eq.trans ?_ (ratioZero (l := fun a => φ (u i a)) hx hy (p i) (ch i))
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro t _
  have hne : φ (v a / v t) ≠ 0 :=
    (map_ne_zero_iff φ φ.injective).mpr (div_ne_zero (hv a) (hv t))
  change wedge x y a t * φ (v a / v t) * φ ((u i a / u i t) / (v a / v t)) = _
  rw [map_div₀ φ (u i a / u i t), mul_assoc, mul_div_cancel₀ _ hne, map_div₀]

/-- An absolute constant. Optimizing it has no effect on the asymptotic argument. -/
def coeffConstant : ℝ := 512 ^ 36

theorem boundedMinimal [NumberField K] {φ : K →+* ℂ} {u : I → J → K} {p : I → ℂ}
    {b : J → ℂ} (ch : ChordData φ u p b) {v : J → K} (hv : ∀ j, v j ≠ 0)
    {H : ℝ} (hn : 0 ≤ H) (ht : ∀ i a b, h (rect (u i) v a b) ≤ H) :
    ∃ d, Minimal u v d ∧ ∀ a b, h (d a b) ≤ coeffConstant * (1 + H) :=
  shortRelation φ hn ht (chordDependence ch hv)

/-- Conditional six-anchor proposition. The hypothesis 'law' is precisely the
conclusion of chordRelationLaw in IndependentRoots.lean. -/
theorem sixAnchorsOfRelationLaw [NumberField K] {φ : K →+* ℂ} {u : I → J → K}
    {p : I → ℂ} {b : J → ℂ} {H : ℝ} (ref : I)
    (ch : ChordData φ u p b) (hu : ∀ i j, u i j ≠ 0) (hn : 0 ≤ H)
    (ht : ∀ i a b, h (rect (u i) (u ref) a b) ≤ H) (law : RelationLaw u) :
    ∃ i j, h (u i j) ≤ Real.log 6 + 6 * (coeffConstant * (1 + H) + H) := by
  obtain ⟨d,m,hd⟩ := boundedMinimal ch (hu ref) hn ht
  exact smallEntry m law hu (hu ref) hd ht

end
end RichCircles
