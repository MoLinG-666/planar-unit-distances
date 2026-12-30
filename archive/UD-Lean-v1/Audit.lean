module

import RichCircles

/- The first print shows the exact target. It is a definition, without a proof. -/
#print RichCircles.RichCircleBound
#print RichCircles.Rich
#print RichCircles.RelationLaw
#check RichCircles.noTable

/- Kernel dependencies of the results proved here. -/
#print axioms RichCircles.chord
#print axioms RichCircles.weightedTent
#print axioms RichCircles.integrateMinority
#print axioms RichCircles.minorityLimit
#print axioms RichCircles.recoverSquare
#print axioms RichCircles.sumProducts
#print axioms RichCircles.heightFromSquare
#print axioms RichCircles.entryBound
#print axioms RichCircles.witnessRow
#print axioms RichCircles.smallEntry
#print axioms RichCircles.noTable

-- Six-anchor extension. The former premise is discharged by independentRoots below.
#print RichCircles.Stable
#print RichCircles.RootChoiceClaim
#check RichCircles.sixAnchorsOfRootChoice
#print axioms RichCircles.descend
#print axioms RichCircles.shortRelation
#print axioms RichCircles.twoForms
#print axioms RichCircles.chordDependence
#print axioms RichCircles.boundedMinimal
#print axioms RichCircles.sixAnchorsOfRelationLaw
#print axioms RichCircles.skewFromFlips
#print axioms RichCircles.annihilateAway
#print axioms RichCircles.pairAway
#print axioms RichCircles.removeExceptional
#print axioms RichCircles.lawFromStable
#print axioms RichCircles.sixAnchorsOfRootChoice

-- The independent-root proof and its application to the proposition.
#check RichCircles.transferRatio
#check RichCircles.independentRoots
#check RichCircles.chordRelationLaw
#check RichCircles.sixAnchors
#check RichCircles.noLargeRotations
#print axioms RichCircles.independentDiscs
#print axioms RichCircles.normDetect
#print axioms RichCircles.keepNonSquare
#print axioms RichCircles.Weight.norm_le
#print axioms RichCircles.adjoinStep
#print axioms RichCircles.sixTower
#print axioms RichCircles.transferW
#print axioms RichCircles.transferRatio
#print axioms RichCircles.independentRoots
#print axioms RichCircles.chordRelationLaw
#print axioms RichCircles.heightNormalization
#print axioms RichCircles.sixAnchorConstant_pos
#print axioms RichCircles.sixAnchors
#print axioms RichCircles.noLargeRotations

-- Sections 3 and 4. These statements include the order of all choices.
open RichCircles.Walk
#check Graph.fourEdgePartition
#check Graph.simultaneousTests
#check Graph.simultaneousGrids
#print axioms Graph.transpose
#print axioms Graph.offDiagonal
#print axioms Graph.rhoBound
#print axioms Graph.domination
#print axioms Graph.repairCost
#print axioms Graph.branchSquare
#print axioms Graph.walkCorrelation
#print axioms Partition.cutGain
#print axioms Partition.preserve
#print axioms Graph.refineStep
#print axioms Graph.stateBound
#print axioms Graph.fourEdgePartition
#print axioms Graph.simultaneousTests
#print axioms Graph.groupEval
#print axioms Graph.signedIdentity
#print axioms Graph.signedEstimate
#print axioms signPair
#print axioms signSquares
#print axioms Graph.recoverScore
#print axioms Graph.recoverGap
#print axioms Graph.gridEstimate
#print axioms Graph.simultaneousGrids
#check Graph.simultaneousFamily
#print axioms Graph.anyGrid
#print axioms Graph.simultaneousFamily

-- Arithmetic profiles, local graphs and analytic hypotheses.
open RichCircles.Cuts
#print Params
#print Place
#print Site
#print Kernel
#print Primitive
#print Mark
#print Pairs
#print Miss
#print Square
#print Window
#print Budget
#print Cloud
#print Sample
#print Band
#print Bands
#print Series
#check Series.assertionA
#print axioms Modulus.balance
#print axioms pathFormula
#print axioms shifted
#print axioms smoothKernel
#print axioms smoothCharts
#print axioms mismatchFull
#print axioms mismatchTail
#print axioms Charts.single
#print axioms Place.switched
#print axioms Place.doubleBound
#print axioms Mark.detect
#print axioms Miss.bound
#print axioms Pairs.bound
#print axioms RichCircles.Walk.Graph.firstWeighted
#print axioms RichCircles.Walk.Graph.secondWeighted
#print axioms RichCircles.Walk.Graph.groupMarginal
#print axioms RichCircles.Walk.Graph.squareData
#print axioms Site.master
#print axioms Site.both
#print axioms Sample.obstruction
#print axioms Bands.force
#print axioms Window.endCost
#print axioms Window.outside
#print axioms Budget.uniform
#print axioms Budget.extreme
#print axioms Series.uniform
#print axioms Series.assertionA

-- Inputs from actual label events, and the precise threshold quantifiers.
#check Star.marking
#check makeMiss
#check makePairs
#check RichCircles.Walk.Graph.squareData
#check smoothCharts
#check pathFormula
#check Cloud.sampleCost
#check modulusLimit
#check Series.uniformLittleO
#check Budget.realCuts
#print axioms Star.cell
#print axioms Star.marking
#print axioms makeMiss
#print axioms makePairs
#print axioms Cloud.sampleCost
#print axioms modulusLimit
#print axioms Series.uniformLittleO
#print axioms Budget.realCuts
