module

public import RichCircles.Elimination

/-! Choose a smallest support over the larger field. Elimination on that
support gives a relation over K. Its support cannot shrink. -/
@[expose] public section
namespace RichCircles
noncomputable section
open Finset
variable {I K F : Type*} [Field K] [Field F]

def offDiag : Finset Col := univ.filter (fun q => q.1 ≠ q.2)
def table (u : I → J → K) (v : J → K) (i : I) (q : Col) := rect (u i) v q.1 q.2

lemma restrictSum {R : Type*} [CommRing R] {s : Finset Col} {e : Col → R}
    (he : ∀ q ∉ s, e q = 0) (f : Col → R) :
    (∑ q ∈ s, e q * f q) = ∑ q, e q * f q :=
  sum_subset (subset_univ s) fun q _ hq => by rw [he q hq, zero_mul]

lemma liftDep (φ : K →+* F) {A : I → Col → K} {s : Finset Col} {e : Col → K}
    (he : ∀ q ∉ s, e q = 0) (hne : ∃ q, e q ≠ 0)
    (rel : ∀ i, ∑ q, e q * A i q = 0) : Dep φ A s := by
  obtain ⟨q,hq⟩ := hne
  refine ⟨fun a => φ (e a), ⟨q, by_contra fun hn => hq (he q hn),
    (map_ne_zero_iff φ φ.injective).mpr hq⟩, ?_⟩
  intro i
  have hv := congrArg φ ((restrictSum he (A i)).trans (rel i))
  simpa only [map_sum, map_mul, map_zero] using hv

theorem leastDep {φ : K →+* F} {A : I → Col → K} (dep : Dep φ A offDiag) :
    ∃ s ⊆ offDiag, Dep φ A s ∧ ∀ q ∈ s, ¬Dep φ A (s.erase q) := by
  classical
  let U := offDiag.powerset.filter (Dep φ A)
  have hu : U.Nonempty := ⟨offDiag, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), dep⟩⟩
  obtain ⟨s,hs,minimal⟩ := exists_min_image U card hu
  obtain ⟨hs',ds⟩ := mem_filter.mp hs
  have hsub := mem_powerset.mp hs'
  refine ⟨s,hsub,ds,?_⟩
  intro q hq dq
  have hlt := card_erase_lt_of_mem hq
  exact (not_le.mpr hlt) (minimal _ (mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.trans (erase_subset q s) hsub),dq⟩))

/-- The existence of a minimal relation with bounded coefficients now follows
from a complex dependence and the rectangle height bound alone. -/
theorem shortRelation [NumberField K] (φ : K →+* F) {u : I → J → K} {v : J → K}
    {H : ℝ} (hn : 0 ≤ H) (ht : ∀ i a b, h (rect (u i) v a b) ≤ H)
    (dep : Dep φ (table u v) offDiag) :
    ∃ d, Minimal u v d ∧ ∀ a b, h (d a b) ≤ 512 ^ 36 * (1 + H) := by
  classical
  obtain ⟨s,hs,ds,mn⟩ := leastDep dep
  have hb : 1 ≤ 1 + H := by linarith
  have hA : ∀ i q, h (table u v i q) ≤ 1 + H :=
    fun i q => (ht i q.1 q.2).trans (by linarith)
  obtain ⟨e,⟨p,hp,hep⟩,rel,he⟩ := descend φ s _ _ hb hA ds
  let t : Col → K := fun q => if q ∈ s then e q else 0
  let d : J → J → K := fun a b => t (a,b)
  have outside : ∀ q ∉ s, t q = 0 := fun q hq => by simp [t,hq]
  refine ⟨d, ⟨?_,?_,?_,?_⟩,?_⟩
  · intro a
    apply outside (a,a)
    intro ha
    exact (mem_filter.mp (hs ha)).2 rfl
  · exact ⟨p.1,p.2,by simpa [d,t,hp] using hep⟩
  · intro i
    have hh : (∑ q, t q * table u v i q) = 0 := by
      rw [← restrictSum outside (table u v i)]
      refine Eq.trans ?_ (rel i)
      apply sum_congr rfl
      intro q hq
      simp [t,hq]
    rw [Fintype.sum_prod_type] at hh
    exact hh
  · intro g hg smaller grel a b
    obtain ⟨j,k,hd,hg0⟩ := smaller
    have hjk : (j,k) ∈ s := by
      by_contra hnot
      exact hd (outside (j,k) hnot)
    by_contra hab
    let f : Col → K := fun q => g q.1 q.2
    apply mn (j,k) hjk
    refine liftDep φ (e := f) ?_ ⟨(a,b),hab⟩ ?_
    · intro q hq
      by_cases heq : q = (j,k)
      · subst q
        exact hg0
      · exact hg q.1 q.2 (outside q (fun hmem => hq (mem_erase.mpr ⟨heq,hmem⟩)))
    · intro i
      rw [Fintype.sum_prod_type]
      exact grel i
  · intro a b
    change h (t (a,b)) ≤ _
    by_cases hmem : (a,b) ∈ s
    · simp only [t, hmem, ite_true]
      exact (he _ hmem).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (colCard s)) (by linarith))
    · rw [outside _ hmem, h, Height.logHeight₁_zero, zero_div]
      exact mul_nonneg (by norm_num) (by linarith)

end
end RichCircles
