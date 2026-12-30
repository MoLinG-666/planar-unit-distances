module

public import RichCircles.Weights

/-! Construct the ring of weighted radical expressions one generator at a time.
The source rows choose their roots separately. A second specialization at q
can use an entirely different set of roots. -/
@[expose] public section
namespace RichCircles
noncomputable section
open MvPolynomial Finset

variable {I : Type*}

structure RadicalTower (b : J → ℂ) (p : I → ℂ) (q : ℂ)
    (s : I → J → ℂ) (t : J → ℂ) (S : Finset J) (d : ℤ) where
  R : Type
  [ringR : CommRing R]
  [domainR : NoZeroDivisors R]
  [charR : CharZero R]
  w : Weight R
  base : Poly →+* R
  root : J → R
  wtBase : ∀ {n f}, polyWeight.le n f → w.le n (base f)
  wtRoot : ∀ j ∈ S, w.le 2 (root j)
  independent : ∀ U : Finset J, Disjoint U S → U.Nonempty →
    NonSquare (base (∏ j ∈ U, disc (b j)))
  sample : I → R →+* ℂ
  target : R →+* ℂ
  sampleBase : ∀ i f, sample i (base f) = atPoint (p i) f
  targetBase : ∀ f, target (base f) = atPoint q f
  sampleRoot : ∀ i j, j ∈ S → sample i (root j) = s i j
  targetRoot : ∀ j ∈ S, target (root j) = t j
  detect : ∀ f, w.le d f → (∀ i, sample i f = 0) → f = 0

attribute [instance] RadicalTower.ringR RadicalTower.domainR RadicalTower.charR

variable {b : J → ℂ} {p : I → ℂ} {q : ℂ} {s : I → J → ℂ} {t : J → ℂ}
    {S : Finset J} {d : ℤ}

def groundTower (hb : Function.Injective b)
    (det : ∀ f : Poly, polyWeight.le d f → (∀ i, atPoint (p i) f = 0) → f = 0) :
    RadicalTower b p q s t ∅ d where
  R := Poly
  w := polyWeight
  base := RingHom.id _
  root := fun _ => 0
  wtBase h := h
  wtRoot := by simp
  independent U _ hU := independentDiscs hb U hU
  sample i := atPoint (p i)
  target := atPoint q
  sampleBase _ _ := rfl
  targetBase _ := rfl
  sampleRoot := by simp
  targetRoot := by simp
  detect := det

/-- Each new square root halves the weight up to which evaluations are
known to detect a nonzero element. Take a norm to get back to the old ring. -/
def adjoinStep (T : RadicalTower b p q s t S (2*d)) (j : J) (hj : j ∉ S)
    (hs : ∀ i, s i j ^ 2 = atPoint (p i) (disc (b j)))
    (ht : t j ^ 2 = atPoint q (disc (b j))) :
    RadicalTower b p q s t (insert j S) d := by
  let a := T.base (disc (b j))
  have ha : NonSquare a := by
    simpa only [prod_singleton] using
      T.independent {j} (by simpa using hj) (singleton_nonempty j)
  have wa : T.w.le 4 a :=
    T.wtBase (show polyWeight.le 4 (disc (b j)) from
      Or.inr (by exact_mod_cast degreeDisc (b j)))
  have es (i : I) : s i j ^ 2 = T.sample i a :=
    (hs i).trans (T.sampleBase i _).symm
  have et : t j ^ 2 = T.target a := ht.trans (T.targetBase _).symm
  letI : NoZeroDivisors (Quad a) := quadDomain ha
  refine {
    R := Quad a
    w := T.w.extend wa
    base := (inc a).comp T.base
    root := fun k => if k = j then rad a else inc a (T.root k)
    wtBase := fun h => T.w.inc_le wa (T.wtBase h)
    wtRoot := ?_
    independent := ?_
    sample := fun i => extendAt (T.sample i) (s i j) (es i)
    target := extendAt T.target (t j) et
    sampleBase := fun i f => (extendInc (T.sample i) _ (es i) (T.base f)).trans (T.sampleBase i f)
    targetBase := fun f => (extendInc T.target _ et (T.base f)).trans (T.targetBase f)
    sampleRoot := ?_
    targetRoot := ?_
    detect := ?_
  }
  · intro k hk
    by_cases he : k = j
    · rw [ite_eq_left he]
      exact T.w.rad_le wa
    · rw [ite_eq_right he]
      exact T.w.inc_le wa (T.wtRoot k ((mem_insert.mp hk).resolve_left he))
  · intro U hU hne
    obtain ⟨hjU, hUS⟩ := disjoint_insert_right.mp hU
    rw [RingHom.comp_apply]
    apply keepNonSquare ha (T.independent U hUS hne)
    have h := T.independent (insert j U) (disjoint_insert_left.mpr ⟨hj,hUS⟩)
      (insert_nonempty j U)
    rw [prod_insert hjU, map_mul] at h
    exact h
  · intro i k hk
    by_cases he : k = j
    · rw [ite_eq_left he,extendRad,he]
    · rw [ite_eq_right he,extendInc]
      exact T.sampleRoot i k ((mem_insert.mp hk).resolve_left he)
  · intro k hk
    by_cases he : k = j
    · rw [ite_eq_left he,extendRad,he]
    · rw [ite_eq_right he,extendInc]
      exact T.targetRoot k ((mem_insert.mp hk).resolve_left he)
  · intro f hf hv
    apply normDetect ha
    exact T.detect _ (T.w.norm_le wa hf) (fun i => vanishNorm (T.sample i) _ (es i) f (hv i))

theorem buildTower (hb : Function.Injective b)
    (hs : ∀ i j, s i j ^ 2 = atPoint (p i) (disc (b j)))
    (ht : ∀ j, t j ^ 2 = atPoint q (disc (b j)))
    (S : Finset J) (d : ℤ)
    (det : ∀ f : Poly, polyWeight.le (2 ^ S.card * d) f →
        (∀ i, atPoint (p i) f = 0) → f = 0) :
    Nonempty (RadicalTower b p q s t S d) := by
  induction S using Finset.induction_on generalizing d with
  | empty =>
    simp only [card_empty,pow_zero,one_mul] at det
    exact ⟨groundTower hb det⟩
  | insert j S hj ih =>
    rw [card_insert_of_notMem hj,pow_succ,mul_assoc] at det
    obtain ⟨T⟩ := ih (2*d) det
    exact ⟨adjoinStep T j hj (fun i => hs i j) (ht j)⟩

theorem sixTower (hb : Function.Injective b) (det : Detects p 256)
    (hs : ∀ i j, s i j ^ 2 = atPoint (p i) (disc (b j)))
    (ht : ∀ j, t j ^ 2 = atPoint q (disc (b j))) :
    Nonempty (RadicalTower b p q s t univ 4) := by
  apply buildTower hb hs ht
  intro f hf hv
  rcases hf with h | h
  · exact h
  · apply det f _ hv
    norm_num [J] at h
    exact_mod_cast h

end
end RichCircles
