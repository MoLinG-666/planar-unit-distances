module

import RichCircles

/- Read the first two definitions to check the geometric hypotheses.
The output file first-check-output.txt records the Lean results. -/
#print RichCircles.J
#print RichCircles.atPoint
#print RichCircles.Detects
#print RichCircles.h
#print RichCircles.sixAnchorConstant
#print RichCircles.coeffConstant

-- Exactly what was previously assumed, followed by its proof.
#print RichCircles.ChordData
#print RichCircles.ratioForm
#print RichCircles.Stable
#print RichCircles.RootChoiceClaim
#check RichCircles.independentRoots
#print axioms RichCircles.independentRoots

-- The final proposition. No extra relation or root-choice premise.
#check RichCircles.sixAnchors
#print axioms RichCircles.sixAnchors
#check RichCircles.noLargeRotations
#print axioms RichCircles.noLargeRotations
