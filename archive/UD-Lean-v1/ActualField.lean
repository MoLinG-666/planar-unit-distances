module
public import ActualExpansion
public import Mathlib.RingTheory.Jacobson.Ring

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk Finset Filter GridPatterns
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q]
variable {G : Graph P Q} {π : Partition Q} {p : Params}


open scoped ComplexConjugate
namespace Reduction
structure Model (G : Graph P Q) where
  K : Type
  [field : Field K]
  [number : NumberField K]
  layout : Layout G K
attribute [instance] Model.field Model.number

lemma number (F : Type) [Field F] [a : Algebra ℚ F] [Algebra.FiniteType ℚ F] : NumberField F := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  have eq : a = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have t : @Algebra.FiniteType ℚ F _ _ DivisionRing.toRatAlgebra := eq ▸ (inferInstance : @Algebra.FiniteType ℚ F _ _ a)
  exact @NumberField.mk F _ _ (@finite_of_finite_type_of_isJacobsonRing ℚ F _ _ DivisionRing.toRatAlgebra _ t)

lemma specialise (A : Type) [CommRing A] [Nontrivial A] [Algebra ℚ A]
    [Algebra.FiniteType ℚ A] :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), Nonempty (A →+* K) := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal A
  let : Field (A ⧸ I) := Ideal.Quotient.field I
  exact ⟨A ⧸ I,inferInstance,(number (A ⧸ I)),⟨Ideal.Quotient.mk I⟩⟩

def gens {T : Type} (z : T → ℂ) :=
  (Set.range z ∪ Set.range (fun x => conj (z x))) ∪
  Set.range (fun i : T × T => (z i.1 - z i.2)⁻¹)
lemma gensFin {T : Type} [Fintype T] (z : T → ℂ) : (gens z).Finite :=
  ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)

variable {T : Type} (z : T → ℂ) {A : Subalgebra ℚ ℂ} (h : gens z ⊆ A)
def liftZ (i : T) : A := ⟨z i,h (.inl (.inl ⟨i,rfl⟩))⟩
def liftW (i : T) : A := ⟨conj (z i),h (.inl (.inr ⟨i,rfl⟩))⟩

lemma transfer [Field K] (φ : A →+* K) (inj : Function.Injective z) :
    Function.Injective (φ ∘ liftZ z h) := by
  intro i j eq
  by_contra hn
  let d : A := ⟨(z i-z j)⁻¹,h (.inr ⟨(i,j),rfl⟩)⟩
  have e : (liftZ z h i - liftZ z h j) * d = 1 :=
    Subtype.ext (mul_inv_cancel₀ (sub_ne_zero.mpr (inj.ne hn)))
  have u := congrArg φ e
  simp only [Function.comp_apply] at eq
  rw [map_mul,map_sub,eq,sub_self,zero_mul,map_one] at u
  exact zero_ne_one u

def Model.separated (M : Model G) : Prop :=
  Function.Injective M.layout.w ∧ Function.Injective M.layout.b ∧ ∃ i : M.K, i^2 = -1

theorem realizeBoth (z : P → ℂ) (u : Q → ℂ) (iz : Function.Injective z)
    (iu : Function.Injective u) (dist : ∀ x q, G.edge x q → ‖z x - u q‖ = 1) :
    ∃ M : Model G, M.separated := by
  let w := fun x => conj (z x)
  let v := fun q => conj (u q)
  let A := Algebra.adjoin ℚ ((gens z ∪ gens u) ∪ ((gens w ∪ gens v) ∪ {Complex.I}))
  have : Algebra.FiniteType ℚ A := Algebra.FiniteType.adjoin_of_finite
    (((gensFin z).union (gensFin u)).union (((gensFin w).union (gensFin v)).union (Set.finite_singleton _)))
  have hz : gens z ⊆ A := fun _ hx => Algebra.subset_adjoin (.inl (.inl hx))
  have hu : gens u ⊆ A := fun _ hx => Algebra.subset_adjoin (.inl (.inr hx))
  have hw : gens w ⊆ A := fun _ hx => Algebra.subset_adjoin (.inr (.inl (.inl hx)))
  have hv : gens v ⊆ A := fun _ hx => Algebra.subset_adjoin (.inr (.inl (.inr hx)))
  let i : A := ⟨Complex.I,Algebra.subset_adjoin (.inr (.inr rfl))⟩
  have hi : i^2 = -1 := Subtype.ext Complex.I_sq
  obtain ⟨K,field,nf,⟨φ⟩⟩ := specialise A
  have eq (x q) (e : G.edge x q) :
      (φ (liftZ z hz x)-φ (liftZ u hu q)) * (φ (liftW z hz x)-φ (liftW u hu q)) = 1 := by
    have E : (liftZ z hz x-liftZ u hu q)*(liftW z hz x-liftW u hu q) = 1 := by
      apply Subtype.ext
      change (z x-u q)*(conj (z x)-conj (u q)) = 1
      rw [← map_sub,Complex.mul_conj,Complex.normSq_eq_norm_sq,dist x q e]
      norm_num
    rw [← map_sub,← map_sub,← map_mul,E,map_one]
  refine ⟨⟨K,⟨_,_,φ ∘ liftW z hz,φ ∘ liftW u hu,transfer z hz φ iz,transfer u hu φ iu,
    fun x q e => left_ne_zero_of_mul_eq_one (eq x q e),
    fun x q e => (inv_eq_of_mul_eq_one_right (eq x q e)).symm⟩⟩,?_,?_,φ i,?_⟩
  · exact transfer w hw φ ((starRingEnd ℂ).injective.comp iz)
  · exact transfer v hv φ ((starRingEnd ℂ).injective.comp iu)
  · change (φ i)^2 = -1
    rw [←map_pow,hi,map_neg,map_one]

theorem realize (z : P → ℂ) (u : Q → ℂ) (iz : Function.Injective z)
    (iu : Function.Injective u) (dist : ∀ x q, G.edge x q → ‖z x - u q‖ = 1) :
    Nonempty (Model G) :=
  (realizeBoth z u iz iu dist).nonempty
end Reduction

end RichCircles.Cuts.Arithmetic
end
