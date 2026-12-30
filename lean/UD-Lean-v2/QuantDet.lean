module
public import QuantDetHeight
public import EndIndependentRoots

/-! Sharp quantitative version of the six-anchor conclusion. The prior descent
theorem is used only for existence of a minimal relation. Its coefficient height
bound is discarded. The two masked determinants provide the numerical bound. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant
open NumberField Real Finset Cuts.Arithmetic
open scoped Classical

variable {K I : Type*} [Field K] [NumberField K] [Fintype I]
  {φ : K →+* ℂ} {u : I → J → K} {p : I → Split.XY} {b : J → Split.XY}
  {S : Finset (FinitePlace K)} {E₀ : ℝ} {U : I → Index K → ℝ} {V : J → Index K → ℝ}

private lemma minimal_raw (ch : Split.ChordData φ u p b) :
    ∃ d, Minimal u (fun _ => 1) d := by
  let height (l : I × J × J) := h (rect (u l.1) (fun _ => 1) l.2.1 l.2.2)
  obtain ⟨H,hH⟩ := (Set.finite_range height).bddAbove
  have ht (i : I) (a b : J) : h (rect (u i) (fun _ => 1) a b) ≤ max 0 H :=
    le_max_of_le_right (hH (Set.mem_range_self (f := height) (i,a,b)))
  obtain ⟨d,m,_⟩ := Split.boundedMinimal (v := fun _ => (1 : K)) (H := max 0 H)
    ch (fun _ => one_ne_zero) (le_max_left _ _) ht
  exact ⟨d,m⟩

/-- From the split chord equations, separation of the anchors, detection up
to degree 256, and the averaged error estimates to a small entry. -/
theorem sixAnchorsSharp (hb : Split.Sep b) (det : Split.Detects p 256)
    (ch : Split.ChordData φ u p b) (hu : ∀ i j, u i j ≠ 0)
    (hc : ∀ i j, Covers S (u i j))
    (err : ∀ i j, (weights S).E (fun v =>
      |log ((md v).ab (u i j)) - U i v + V j v|) ≤ E₀) :
    ∃ i j, h (u i j) ≤ 38 + 90 * E₀ := by
  obtain ⟨d,m⟩ := minimal_raw ch
  obtain ⟨D⟩ := ratio_minors (Split.chordRelationLaw hb det ch hu) hu m
  exact ⟨D.i,D.j,determinant_entry D hu hc err⟩

/-- The numerical contradiction, with the constants of the appendix. -/
theorem sixAnchorsContradiction (hb : Split.Sep b) (det : Split.Detects p 256)
    (ch : Split.ChordData φ u p b) (hu : ∀ i j, u i j ≠ 0)
    (hc : ∀ i j, Covers S (u i j))
    (err : ∀ i j, (weights S).E (fun v =>
      |log ((md v).ab (u i j)) - U i v + V j v|) ≤ E₀)
    {scale : ℝ} (hs : 50000 < scale) (he : E₀ ≤ 0.0027 * scale)
    (high : ∀ i j, scale / 4 ≤ h (u i j)) : False := by
  obtain ⟨i,j,small⟩ := sixAnchorsSharp hb det ch hu hc err
  linarith only [high i j, small, hs, he]

end RichCircles.Quant
end
