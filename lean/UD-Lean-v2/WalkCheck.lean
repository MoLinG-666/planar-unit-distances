module

import RichCircles.WalkFamily

/- Start here for the four-edge lemma and the simultaneous grid estimate.
Read the existential quantifier before the quantifiers for g or for the labels. -/
open RichCircles.Walk
#print Graph
#print Graph.K
#print Graph.κ
#print Graph.wq
#print Graph.m
#print Partition.mean
#print Graph.Good
#check Graph.fourEdgePartition
#check Graph.simultaneousTests

/- The two experiments, the equality score and the two label distributions. -/
#print Graph.group
#check Graph.groupEval
#print Graph.paths
#print eqScore
#print pathScore
#print freq
#check Graph.signedIdentity
#check Graph.gridEstimate
#check Graph.simultaneousGrids

#print axioms Graph.fourEdgePartition
#print axioms Graph.simultaneousTests
#print axioms Graph.gridEstimate
#print axioms Graph.simultaneousGrids

/- The family index I and each label type A i may be infinite. -/
#print occupied
#check Graph.simultaneousFamily
#print axioms Graph.anyGrid
#print axioms Graph.simultaneousFamily
