module
public import EndLimit

/-! The theorem for arbitrary finite point sets and finite families of centres. -/
@[expose] public section
namespace RichCircles
open Cuts.Arithmetic

/-- For each b > 2 the uniform bound holds in a power range of k. -/
theorem richCircleBound : RichCircleBound := by
  by_contra bad
  obtain ⟨b,r,_,⟨M,_⟩,limits⟩ := Pick.assertionA_of_failure bad
  exact Finish.impossible r M (limits M).1 (limits M).2

end RichCircles
