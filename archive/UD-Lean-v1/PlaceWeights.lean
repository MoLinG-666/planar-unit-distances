module
public import RichCircles.Proposition
public import SquareGeometry

/-! Finitely many active places, chosen once for a finite set of elements.
Mathlib's finite absolute value includes the local multiplicity. -/
@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open NumberField Real Finset
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]

abbrev Index (K : Type*) [Field K] [NumberField K] := InfinitePlace K ⊕ FinitePlace K

def degree (K : Type*) [Field K] [NumberField K] : ℝ := Module.finrank ℚ K

lemma degree_pos (K : Type*) [Field K] [NumberField K] : 0 < degree K := by
  simpa only [NumberField.totalWeight_eq_finrank, degree] using RichCircles.weightPositive K

def md : Index K → Modulus K
  | .inl w => Modulus.ordinary w.val
  | .inr w => Modulus.ultra w.val (FinitePlace.add_le w)

def arch (a : ℝ) : Index K → ℝ
  | .inl _ => a
  | .inr _ => 0

def locals (x : K) : Finset (FinitePlace K) :=
  if h : x ≠ 0 then (FinitePlace.hasFiniteMulSupport h).toFinset else ∅

def active (T : Finset K) : Finset (FinitePlace K) := T.biUnion locals

def Covers (S : Finset (FinitePlace K)) (x : K) :=
  ∀ w : FinitePlace K, w ∉ S → w x = 1

lemma covers {T : Finset K} {x : K} (hx : x ∈ T) (hn : x ≠ 0) : Covers (active T) x := by
  intro v hv
  by_contra h
  apply hv
  apply mem_biUnion.mpr
  refine ⟨x,hx,?_⟩
  erw [locals,dite_eq_left hn,Set.Finite.mem_toFinset]
  exact h

variable (S : Finset (FinitePlace K))

def weights : Mass (Index K) where
  set := univ.disjSum S
  w := Sum.elim (fun w : InfinitePlace K => (w.mult:ℝ)/degree K) (fun _ => 1/degree K)
  pos := by
    rintro (v|v)
    · exact div_nonneg (Nat.cast_nonneg _) (degree_pos K).le
    · exact div_nonneg zero_le_one (degree_pos K).le

lemma average (f : Index K → ℝ) :
    (weights S).E f =
      ((∑ w : InfinitePlace K, (w.mult:ℝ)*f (.inl w)) + ∑ w ∈ S, f (.inr w))/degree K := by
  unfold weights Mass.E
  simp only [sum_disjSum,Sum.elim_inl,Sum.elim_inr,add_div,sum_div,div_mul_eq_mul_div,one_mul]

/-- Archimedean weights add up to one. No such normalization is imposed
on the sum of weights including the nonarchimedean places. -/
theorem archAverage (a : ℝ) : (weights S).E (arch a) = a := by
  have h : (∑ w : InfinitePlace K, (w.mult : ℝ)) = degree K := by
    unfold degree; exact_mod_cast (InfinitePlace.sum_mult_eq (K := K))
  rw [average]
  simp only [arch,sum_const_zero,add_zero,← sum_mul,h]
  exact mul_div_cancel_left₀ a (degree_pos K).ne'

lemma infinite_complex {i : K} (hi : i^2 = -1) (w : InfinitePlace K) : w.IsComplex := by
  rw [← InfinitePlace.not_isReal_iff_isComplex]
  intro hw
  let r := InfinitePlace.embedding_of_isReal hw
  have e : (r i)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  linarith only [e,sq_nonneg (r i)]

lemma finiteProduct {x : K} (hn : x ≠ 0) (hs : Covers S x) :
    (∏ v : InfinitePlace K, v x ^ v.mult) * (∏ v ∈ S, v x) = 1 := by
  have h := NumberField.prod_abs_eq_one hn
  have sub : Function.mulSupport (fun v : FinitePlace K => v x) ⊆ (S : Set (FinitePlace K)) := by
    intro v hv
    by_contra hn'
    exact hv (hs v hn')
  rwa [finprod_eq_prod_of_mulSupport_subset _ sub] at h

theorem normalizedProduct {x : K} (hn : x ≠ 0) (hs : Covers S x) :
    (weights S).E (fun v => log ((md v).ab x)) = 0 := by
  have hp (v : InfinitePlace K) (_ : v ∈ (univ : Finset (InfinitePlace K))) :
      v x ^ v.mult ≠ 0 := pow_ne_zero _ (v.val.pos hn).ne'
  have hf (v : FinitePlace K) (_ : v ∈ S) : v x ≠ 0 := (v.val.pos hn).ne'
  have h := congrArg log (finiteProduct S hn hs)
  rw [log_mul (prod_ne_zero_iff.mpr hp) (prod_ne_zero_iff.mpr hf),log_prod hp,
    log_prod hf,log_one] at h
  simp only [log_pow] at h
  rw [average]
  change ((∑ v : InfinitePlace K, (v.mult:ℝ)*log (v x)) + ∑ v ∈ S, log (v x))/degree K = 0
  rw [h,zero_div]

theorem normalizedHeight {x : K} (hs : Covers S x) :
    (weights S).E (fun v => log⁺ ((md v).ab x)) = RichCircles.h x := by
  have sub : Function.support (fun v : FinitePlace K => log⁺ (v x)) ⊆
      (S : Set (FinitePlace K)) := by
    intro v hv
    by_contra hn'
    apply hv
    simp [hs v hn']
  rw [average,RichCircles.heightNormalization,NumberField.logHeight₁_eq,
    finsum_eq_sum_of_support_subset _ sub]
  rfl

theorem twiceHeight {x : K} (hn : x ≠ 0) (hs : Covers S x) :
    (weights S).E (fun v => |log ((md v).ab x)|) = 2*RichCircles.h x := by
  have h (a : ℝ) : |log a| = 2 * log⁺ a - log a := by
    change |log a| = 2 * max 0 (log a) - log a
    rcases le_total 0 (log a) with k|k
    · rw [max_eq_right k,abs_of_nonneg k]; ring
    · rw [max_eq_left k,abs_of_nonpos k]; ring
  simp_rw [h]
  rw [Mass.sub,Mass.mul,normalizedProduct S hn hs,normalizedHeight S hs,sub_zero]

theorem simultaneous (T : Finset K) :
    ∀ x ∈ T, x ≠ 0 →
      (weights (active T)).E (fun v => log ((md v).ab x)) = 0 ∧
      (weights (active T)).E (fun v => |log ((md v).ab x)|) = 2*RichCircles.h x := by
  intro x hx hn
  exact ⟨normalizedProduct _ hn (covers hx hn),twiceHeight _ hn (covers hx hn)⟩

end RichCircles.Cuts.Arithmetic
end
