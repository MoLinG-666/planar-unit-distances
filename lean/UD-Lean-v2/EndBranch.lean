module
public import EndDetection

@[expose] public section
namespace RichCircles.Split
noncomputable section
open MvPolynomial Finset
open scoped ComplexConjugate

def restFactor (b : XY) : Poly :=
  (X 1 - C (b.2)) * (line b.1 * (X 1 - C (b.2)) - C 4)

lemma discSplit (b : XY) : disc b = line b.1 * restFactor b := by
  unfold disc chordPoly restFactor line
  rw [map_ofNat, map_ofNat]
  ring

lemma restNonzero (b : XY) : restrictLine b.1 (restFactor b) ≠ 0 := by
  intro hh
  have he := congrArg (eval ![b.1,b.2 + 1]) hh
  norm_num [restFactor,restrictLine,line] at he

lemma otherNonzero {b c : XY} (h : b.1 ≠ c.1) : restrictLine b.1 (disc c) ≠ 0 := by
  intro hh
  have he := congrArg (eval ![b.1,c.2 + (b.1 - c.1)⁻¹]) hh
  have hne := sub_ne_zero.mpr h
  norm_num [disc,chordPoly,restrictLine,mul_inv_cancel₀ hne] at he

/-- Every nonempty product of distinct discriminants is nonsquare,
including after allowing polynomial denominators. -/
theorem independentDiscs {b : J → XY} (hb : Sep b)
    (s : Finset J) (hs : s.Nonempty) : NonSquare (∏ j ∈ s, disc (b j)) := by
  obtain ⟨j,hj⟩ := hs
  rw [← mul_prod_erase s (fun k => disc (b k)) hj, discSplit (b j), mul_assoc]
  apply simpleFactor
  rw [map_mul,map_prod]
  refine mul_ne_zero (restNonzero _) (prod_ne_zero_iff.mpr ?_)
  intro k hk
  exact otherNonzero (fun he => (mem_erase.mp hk).1 (hb he.symm))

end
end RichCircles.Split
