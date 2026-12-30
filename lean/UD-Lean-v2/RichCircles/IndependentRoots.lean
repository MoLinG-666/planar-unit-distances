module

public import RichCircles.RadicalTower

/-! Transfer the quadratic expression from measured roots to arbitrary
root choices. Neither a nonvanishing discriminant nor an ordering of roots
is needed at any point. -/
@[expose] public section
namespace RichCircles
noncomputable section
open MvPolynomial Finset

variable {I : Type*} {b : J → ℂ} {p : I → ℂ} {q : ℂ}
    {s : I → J → ℂ} {t : J → ℂ}

/-- The expression W from page 14 of the draft. -/
def W {R : Type*} [CommRing R] (c : J → J → R) (L r : J → R) :=
  ∑ j, ∑ k, c j k * ((L j + r j) * (L k - r k))

def values (b : J → ℂ) (q : ℂ) (j : J) := atPoint q (chordPoly (b j))

/-- One zero choice at each detecting row forces vanishing for every choice
of roots at every point. This is the six successive norms argument. -/
theorem transferW (hb : Function.Injective b) (det : Detects p 256)
    (hs : ∀ i j, s i j ^ 2 = atPoint (p i) (disc (b j)))
    (ht : ∀ j, t j ^ 2 = atPoint q (disc (b j))) (c : J → J → ℂ)
    (hrel : ∀ i, W c (values b (p i)) (s i) = 0) : W c (values b q) t = 0 := by
  obtain ⟨T⟩ := sixTower hb det hs ht
  let A := W (fun j k => T.base (C (c j k))) (fun j => T.base (chordPoly (b j))) T.root
  have hl (j : J) : T.w.le 2 (T.base (chordPoly (b j))) :=
    T.wtBase (Or.inr (by exact_mod_cast degreeChord (b j)))
  have hr (j : J) := T.wtRoot j (mem_univ j)
  have hc (j k : J) : T.w.le 0 (T.base (C (c j k))) := T.wtBase (Or.inr (by simp))
  have hA : T.w.le 4 A := by
    apply T.w.sum
    intro j
    apply T.w.sum
    intro k
    exact T.w.mul (hc j k) (T.w.mul (T.w.add (hl j) (hr j)) (T.w.sub (hl k) (hr k)))
  have ec (z a : ℂ) : atPoint z (C a) = a := by simp [atPoint]
  have hz : A = 0 := by
    apply T.detect A hA
    intro i
    have he (j : J) := T.sampleRoot i j (mem_univ j)
    simpa only [A,W,map_sum,map_add,map_sub,map_mul,T.sampleBase,ec,he,values] using hrel i
  have he (j : J) := T.targetRoot j (mem_univ j)
  have htarget := congrArg T.target hz
  simpa only [A,W,map_sum,map_add,map_sub,map_mul,T.targetBase,ec,he,values,map_zero] using htarget

def differences (x : J → ℂ) (j : J) := x j - (x j)⁻¹

lemma differencesSquare {x : J → ℂ} (hx : ∀ j, x j ≠ 0)
    (ch : ∀ j, x j + (x j)⁻¹ = values b q j) (j : J) :
    differences x j ^ 2 = atPoint q (disc (b j)) := by
  unfold differences disc
  rw [map_sub,map_pow,← show x j + (x j)⁻¹ = atPoint q (chordPoly (b j)) from ch j,
    show atPoint q (C 4) = 4 by simp [atPoint]]
  calc
    _ = (x j + (x j)⁻¹)^2 - 4 * (x j * (x j)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (hx j),mul_one]

lemma W_eq_four (c : J → J → ℂ) {x L : J → ℂ} (ch : ∀ j, x j + (x j)⁻¹ = L j) :
    W c L (differences x) = 4 * ratioForm c x := by
  unfold W ratioForm
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  rw [← ch j, ← ch k, div_eq_mul_inv]
  unfold differences
  ring

/-- Stronger transfer statement with complex coefficients. It applies even
if the target is outside the detecting rows. -/
theorem transferRatio (hb : Function.Injective b) (det : Detects p 256)
    {u : I → J → ℂ} (hu : ∀ i j, u i j ≠ 0)
    (ch : ∀ i j, u i j + (u i j)⁻¹ = values b (p i) j)
    (c : J → J → ℂ) (rel : ∀ i, ratioForm c (u i) = 0)
    {x : J → ℂ} (hx : ∀ j, x j ≠ 0) (hx' : ∀ j, x j + (x j)⁻¹ = values b q j) :
    ratioForm c x = 0 := by
  have hz := transferW (s := fun i => differences (u i)) hb det
    (fun i => differencesSquare (hu i) (ch i)) (differencesSquare hx hx') c
    (fun i => by rw [W_eq_four c (ch i), rel i, mul_zero])
  rw [W_eq_four c hx'] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

variable {K : Type*} [Field K]

lemma mapRatio (φ : K →+* ℂ) (c : J → J → K) (x : J → K) :
    φ (ratioForm c x) = ratioForm (fun j k => φ (c j k)) (fun j => φ (x j)) := by
  simp only [ratioForm,map_sum,map_mul,map_div₀]

/-- Full proof of the independent-root assertion stated in Detection.lean. -/
theorem independentRoots (I K : Type*) [Field K] : RootChoiceClaim I K := by
  intro φ u p b hb det ch hu c _ rel i x hx
  have hu' (r : I) (j : J) : φ (u r j) ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr (hu r j)
  have ch' (r : I) (j : J) : φ (u r j) + (φ (u r j))⁻¹ = values b (p r) j := by
    rw [values,evalChord]
    exact ch r j
  have hc (r : I) : ratioForm (fun j k => φ (c j k)) (fun j => φ (u r j)) = 0 := by
    rw [← mapRatio,rel r,map_zero]
  apply φ.injective
  rw [mapRatio,map_zero]
  apply transferRatio (q := p i) (u := fun r j => φ (u r j)) hb det hu' ch' _ hc
  · intro j
    rcases hx j with he|he
    · rw [he]; exact hu' i j
    · rw [he,map_inv₀]; exact inv_ne_zero (hu' i j)
  · intro j
    rcases hx j with he|he
    · rw [he]; exact ch' i j
    · rw [he,map_inv₀,inv_inv,add_comm]; exact ch' i j

/-- The two coefficient identities for every off-diagonal relation. -/
theorem chordRelationLaw {φ : K →+* ℂ} {u : I → J → K}
    (hb : Function.Injective b) (det : Detects p 256)
    (ch : ChordData φ u p b) (hu : ∀ i j, u i j ≠ 0) : RelationLaw u :=
  lawFromStable ch hu det (independentRoots I K φ u p b hb det ch hu)

end
end RichCircles
