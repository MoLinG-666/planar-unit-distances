import ActualNormalization

/- Read the assumptions and the conclusion before inspecting the dependencies. -/
open RichCircles RichCircles.Cuts RichCircles.Cuts.Arithmetic
#print RichCircleBound
#print Pick.Run
#print Pick.Input
#print Pick.Choice
#print Pick.Winner
#print Pick.score
#print Pick.density
#print Pick.gamma
#print Pick.Input.many
#print Pick.Violation
#print Pick.Run.Models
#print Reduction.Model
#print Reduction.Model.separated
#print Layout
#print Reduction.Model.order
#print Reduction.Model.f
#print Reduction.Model.primes
#print Reduction.Model.scaled
#print Reduction.Model.S
#print Reduction.Model.F
#check Pick.Run.assertionA
#check Pick.Run.separated
#check Pick.Run.uniform
#check Pick.assertionA_of_failure

#check RichCircles.Cuts.Arithmetic.Edge.split
#check RichCircles.Cuts.Arithmetic.Edge.one
#check RichCircles.Cuts.Arithmetic.Edge.rect_le
#check RichCircles.Cuts.Arithmetic.Edge.massEq
#check RichCircles.Cuts.Arithmetic.Edge.crossEq
#check RichCircles.Cuts.Arithmetic.Edge.compl
#check RichCircles.Cuts.Arithmetic.Expansion.agreement
#check RichCircles.Cuts.Arithmetic.Reduction.number
#check RichCircles.Cuts.Arithmetic.Reduction.specialise
#check RichCircles.Cuts.Arithmetic.Reduction.gensFin
#check RichCircles.Cuts.Arithmetic.Reduction.transfer
#check RichCircles.Cuts.Arithmetic.Reduction.realizeBoth
#check RichCircles.Cuts.Arithmetic.Reduction.realize
#check RichCircles.Cuts.Arithmetic.Edge.penalty
#check RichCircles.Cuts.Arithmetic.Edge.avP
#check RichCircles.Cuts.Arithmetic.Edge.tails
#check RichCircles.Cuts.Arithmetic.Edge.code_eq
#check RichCircles.Cuts.Arithmetic.Edge.starMass
#check RichCircles.Cuts.Arithmetic.Edge.fail0
#check RichCircles.Cuts.Arithmetic.Edge.oriented
#check RichCircles.Cuts.Arithmetic.Edge.marking
#check RichCircles.Cuts.Arithmetic.Edge.first
#check RichCircles.Cuts.Arithmetic.Edge.second
#check RichCircles.Cuts.Arithmetic.Edge.leftE
#check RichCircles.Cuts.Arithmetic.Edge.rightE
#check RichCircles.Cuts.Arithmetic.Edge.score
#check RichCircles.Cuts.Arithmetic.Edge.pairs
#check RichCircles.Cuts.Arithmetic.Edge.parE
#check RichCircles.Cuts.Arithmetic.Edge.bitAnd
#check RichCircles.Cuts.Arithmetic.Edge.neg
#check RichCircles.Cuts.Arithmetic.Edge.parHit
#check RichCircles.Cuts.Arithmetic.Edge.correctness
#check RichCircles.Cuts.Arithmetic.Edge.gridOne
#check RichCircles.Cuts.Arithmetic.Edge.agreeOrd
#check RichCircles.Cuts.Arithmetic.Edge.actualBoth
#check RichCircles.Cuts.Arithmetic.Layout.avgFailure
#check RichCircles.Cuts.Arithmetic.Layout.avgDouble
#check RichCircles.Cuts.Arithmetic.Pick.num0
#check RichCircles.Cuts.Arithmetic.Pick.numFull
#check RichCircles.Cuts.Arithmetic.Pick.numNeg
#check RichCircles.Cuts.Arithmetic.Pick.totalEq
#check RichCircles.Cuts.Arithmetic.Pick.totalG
#check RichCircles.Cuts.Arithmetic.Pick.volG
#check RichCircles.Cuts.Arithmetic.Pick.Maximal.range
#check RichCircles.Cuts.Arithmetic.Pick.Maximal.linear
#check RichCircles.Cuts.Arithmetic.Pick.Maximal.delP
#check RichCircles.Cuts.Arithmetic.Pick.Maximal.delQ
#check RichCircles.Cuts.Arithmetic.Pick.chord
#check RichCircles.Cuts.Arithmetic.Pick.two
#check RichCircles.Cuts.Arithmetic.Pick.common
#check RichCircles.Cuts.Arithmetic.Pick.counts
#check RichCircles.Cuts.Arithmetic.Pick.pairBound
#check RichCircles.Cuts.Arithmetic.Pick.mpos
#check RichCircles.Cuts.Arithmetic.Pick.cpos
#check RichCircles.Cuts.Arithmetic.Pick.invert
#check RichCircles.Cuts.Arithmetic.Pick.costQ
#check RichCircles.Cuts.Arithmetic.Pick.half
#check RichCircles.Cuts.Arithmetic.Pick.Maximal.deleted
#check RichCircles.Cuts.Arithmetic.Pick.Maximal.high
#check RichCircles.Cuts.Arithmetic.Pick.Maximal.smallBox
#check RichCircles.Cuts.Arithmetic.Edge.miss
#check RichCircles.Cuts.Arithmetic.Layout.marginals
#check RichCircles.Cuts.Arithmetic.Layout.markLevel
#check RichCircles.Cuts.Arithmetic.Layout.tailLevel
#check RichCircles.Cuts.Arithmetic.Layout.localData
#check RichCircles.Cuts.Arithmetic.Pick.portionNum
#check RichCircles.Cuts.Arithmetic.Pick.portionSum
#check RichCircles.Cuts.Arithmetic.Pick.subVol
#check RichCircles.Cuts.Arithmetic.Pick.subTotal
#check RichCircles.Cuts.Arithmetic.Pick.subUpper
#check RichCircles.Cuts.Arithmetic.Pick.size0
#check RichCircles.Cuts.Arithmetic.Pick.whole
#check RichCircles.Cuts.Arithmetic.Pick.winner
#check RichCircles.Cuts.Arithmetic.Pick.Winner.plus
#check RichCircles.Cuts.Arithmetic.Pick.Winner.active
#check RichCircles.Cuts.Arithmetic.Pick.Winner.den
#check RichCircles.Cuts.Arithmetic.Pick.Winner.dominates
#check RichCircles.Cuts.Arithmetic.Pick.Winner.maximal
#check RichCircles.Cuts.Arithmetic.Pick.slack0
#check RichCircles.Cuts.Arithmetic.Pick.existsLarge
#check RichCircles.Cuts.Arithmetic.Pick.Maximal.halfCross
#check RichCircles.Cuts.Arithmetic.Pick.Maximal.expand
#check RichCircles.Cuts.Arithmetic.Mesh.key_eq
#check RichCircles.Cuts.Arithmetic.Mesh.count1
#check RichCircles.Cuts.Arithmetic.Mesh.floorBound
#check RichCircles.Cuts.Arithmetic.Mesh.pos
#check RichCircles.Cuts.Arithmetic.Mesh.tri
#check RichCircles.Cuts.Arithmetic.Mesh.symm
#check RichCircles.Cuts.Arithmetic.Mesh.fine
#check RichCircles.Cuts.Arithmetic.Pick.retain
#check RichCircles.Cuts.Arithmetic.Pick.gamma0
#check RichCircles.Cuts.Arithmetic.Pick.gamma1
#check RichCircles.Cuts.Arithmetic.Pick.Input.pos
#check RichCircles.Cuts.Arithmetic.Pick.Input.initial
#check RichCircles.Cuts.Arithmetic.Pick.choose
#check RichCircles.Cuts.Arithmetic.Pick.Choice.injZ
#check RichCircles.Cuts.Arithmetic.Pick.Choice.injU
#check RichCircles.Cuts.Arithmetic.Pick.Choice.edge
#check RichCircles.Cuts.Arithmetic.Pick.Choice.realize
#check RichCircles.Cuts.Arithmetic.Pick.Choice.upper
#check RichCircles.Cuts.Arithmetic.Pick.Choice.maxGraph
#check RichCircles.Cuts.Arithmetic.Layout.normZ
#check RichCircles.Cuts.Arithmetic.Layout.prodD
#check RichCircles.Cuts.Arithmetic.Layout.ChartsAt.ce
#check RichCircles.Cuts.Arithmetic.Layout.ChartsAt.pe
#check RichCircles.Cuts.Arithmetic.Layout.ChartsAt.near
#check RichCircles.Cuts.Arithmetic.Layout.ChartsAt.atLo
#check RichCircles.Cuts.Arithmetic.Layout.ChartsAt.atHi
#check RichCircles.Cuts.Arithmetic.Pick.factor0
#check RichCircles.Cuts.Arithmetic.Pick.densityPower
#check RichCircles.Cuts.Arithmetic.Pick.Choice.lower
#check RichCircles.Cuts.Arithmetic.Pick.Choice.upperL
#check RichCircles.Cuts.Arithmetic.Pick.Choice.sizePower
#check RichCircles.Cuts.Arithmetic.Pick.Choice.qbound
#check RichCircles.Cuts.Arithmetic.Pick.posPower
#check RichCircles.Cuts.Arithmetic.Pick.state
#check RichCircles.Cuts.Arithmetic.Pick.Choice.ratio
#check RichCircles.Cuts.Arithmetic.Pick.Choice.pointBound
#check RichCircles.Cuts.Arithmetic.Pick.Choice.Kbound
#check RichCircles.Cuts.Arithmetic.Pick.Choice.partitionRate
#check RichCircles.Cuts.Arithmetic.Layout.ChartsAt.comp
#check RichCircles.Cuts.Arithmetic.Layout.ChartsAt.noId
#check RichCircles.Cuts.Arithmetic.Layout.ChartsAt.regionCover
#check RichCircles.Cuts.Arithmetic.Layout.ChartsAt.cost
#check RichCircles.Cuts.Arithmetic.Pick.Run.right
#check RichCircles.Cuts.Arithmetic.Pick.Run.fixed
#check RichCircles.Cuts.Arithmetic.Pick.ramp
#check RichCircles.Cuts.Arithmetic.Pick.tol0
#check RichCircles.Cuts.Arithmetic.Pick.tol64
#check RichCircles.Cuts.Arithmetic.Pick.tolLimit
#check RichCircles.Cuts.Arithmetic.Pick.Run.accuracy
#check RichCircles.Cuts.Arithmetic.Layout.incE
#check RichCircles.Cuts.Arithmetic.Layout.incUnit
#check RichCircles.Cuts.Arithmetic.Layout.ChartsAt.annulus
#check RichCircles.Cuts.Arithmetic.Layout.ChartsAt.regionMem
#check RichCircles.Cuts.Arithmetic.Layout.ChartsAt.mean
#check RichCircles.Cuts.Arithmetic.Layout.ChartsAt.meanCost
#check RichCircles.Cuts.Arithmetic.levelFloor
#check RichCircles.Cuts.Arithmetic.minPattern
#check RichCircles.Cuts.Arithmetic.integrate_floor
#check RichCircles.Cuts.Arithmetic.Stage.rowEq
#check RichCircles.Cuts.Arithmetic.Stage.colEq
#check RichCircles.Cuts.Arithmetic.Stage.chooseBands
#check RichCircles.Cuts.Arithmetic.Pick.Input.countRight
#check RichCircles.Cuts.Arithmetic.Pick.step0
#check RichCircles.Cuts.Arithmetic.Pick.step1
#check RichCircles.Cuts.Arithmetic.Pick.original
#check RichCircles.Cuts.Arithmetic.inf_eq
#check RichCircles.Cuts.Arithmetic.infUnit
#check RichCircles.Cuts.Arithmetic.inf_le
#check RichCircles.Cuts.Arithmetic.Stage.bands
#check RichCircles.Cuts.Arithmetic.Pick.Accurate.scale
#check RichCircles.Cuts.Arithmetic.Pick.Accurate.existsReady
#check RichCircles.Cuts.Arithmetic.Pick.bandLimit
#check RichCircles.Cuts.Arithmetic.Pick.Run.models
#check RichCircles.Cuts.Arithmetic.Reduction.Model.inactive
#check RichCircles.Cuts.Arithmetic.Reduction.Model.integrals
#check RichCircles.Cuts.Arithmetic.Pick.Accurate.sameS
#check RichCircles.Cuts.Arithmetic.Pick.Accurate.sameF
#check RichCircles.Cuts.Arithmetic.Pick.Run.separated
#check RichCircles.Cuts.Arithmetic.Pick.Run.assertionA
#check RichCircles.Cuts.Arithmetic.Pick.Run.uniform
#check RichCircles.Cuts.Arithmetic.Pick.stepLimit
#check RichCircles.Cuts.Arithmetic.Pick.Violation.growth
#check RichCircles.Cuts.Arithmetic.Pick.Violation.many
#check RichCircles.Cuts.Arithmetic.Pick.grow
#check RichCircles.Cuts.Arithmetic.Pick.counterexamples
#check RichCircles.Cuts.Arithmetic.Pick.assertionA_of_failure
#check RichCircles.Cuts.Arithmetic.Reduction.Model.level
#check RichCircles.Cuts.Arithmetic.Reduction.Model.weighted
#check RichCircles.Cuts.Arithmetic.Reduction.Model.bothIntegrals

#print axioms RichCircles.Cuts.Arithmetic.Edge.split
#print axioms RichCircles.Cuts.Arithmetic.Edge.one
#print axioms RichCircles.Cuts.Arithmetic.Edge.rect_le
#print axioms RichCircles.Cuts.Arithmetic.Edge.massEq
#print axioms RichCircles.Cuts.Arithmetic.Edge.crossEq
#print axioms RichCircles.Cuts.Arithmetic.Edge.compl
#print axioms RichCircles.Cuts.Arithmetic.Expansion.agreement
#print axioms RichCircles.Cuts.Arithmetic.Reduction.number
#print axioms RichCircles.Cuts.Arithmetic.Reduction.specialise
#print axioms RichCircles.Cuts.Arithmetic.Reduction.gensFin
#print axioms RichCircles.Cuts.Arithmetic.Reduction.transfer
#print axioms RichCircles.Cuts.Arithmetic.Reduction.realizeBoth
#print axioms RichCircles.Cuts.Arithmetic.Reduction.realize
#print axioms RichCircles.Cuts.Arithmetic.Edge.penalty
#print axioms RichCircles.Cuts.Arithmetic.Edge.avP
#print axioms RichCircles.Cuts.Arithmetic.Edge.tails
#print axioms RichCircles.Cuts.Arithmetic.Edge.code_eq
#print axioms RichCircles.Cuts.Arithmetic.Edge.starMass
#print axioms RichCircles.Cuts.Arithmetic.Edge.fail0
#print axioms RichCircles.Cuts.Arithmetic.Edge.oriented
#print axioms RichCircles.Cuts.Arithmetic.Edge.marking
#print axioms RichCircles.Cuts.Arithmetic.Edge.first
#print axioms RichCircles.Cuts.Arithmetic.Edge.second
#print axioms RichCircles.Cuts.Arithmetic.Edge.leftE
#print axioms RichCircles.Cuts.Arithmetic.Edge.rightE
#print axioms RichCircles.Cuts.Arithmetic.Edge.score
#print axioms RichCircles.Cuts.Arithmetic.Edge.pairs
#print axioms RichCircles.Cuts.Arithmetic.Edge.parE
#print axioms RichCircles.Cuts.Arithmetic.Edge.bitAnd
#print axioms RichCircles.Cuts.Arithmetic.Edge.neg
#print axioms RichCircles.Cuts.Arithmetic.Edge.parHit
#print axioms RichCircles.Cuts.Arithmetic.Edge.correctness
#print axioms RichCircles.Cuts.Arithmetic.Edge.gridOne
#print axioms RichCircles.Cuts.Arithmetic.Edge.agreeOrd
#print axioms RichCircles.Cuts.Arithmetic.Edge.actualBoth
#print axioms RichCircles.Cuts.Arithmetic.Layout.avgFailure
#print axioms RichCircles.Cuts.Arithmetic.Layout.avgDouble
#print axioms RichCircles.Cuts.Arithmetic.Pick.num0
#print axioms RichCircles.Cuts.Arithmetic.Pick.numFull
#print axioms RichCircles.Cuts.Arithmetic.Pick.numNeg
#print axioms RichCircles.Cuts.Arithmetic.Pick.totalEq
#print axioms RichCircles.Cuts.Arithmetic.Pick.totalG
#print axioms RichCircles.Cuts.Arithmetic.Pick.volG
#print axioms RichCircles.Cuts.Arithmetic.Pick.Maximal.range
#print axioms RichCircles.Cuts.Arithmetic.Pick.Maximal.linear
#print axioms RichCircles.Cuts.Arithmetic.Pick.Maximal.delP
#print axioms RichCircles.Cuts.Arithmetic.Pick.Maximal.delQ
#print axioms RichCircles.Cuts.Arithmetic.Pick.chord
#print axioms RichCircles.Cuts.Arithmetic.Pick.two
#print axioms RichCircles.Cuts.Arithmetic.Pick.common
#print axioms RichCircles.Cuts.Arithmetic.Pick.counts
#print axioms RichCircles.Cuts.Arithmetic.Pick.pairBound
#print axioms RichCircles.Cuts.Arithmetic.Pick.mpos
#print axioms RichCircles.Cuts.Arithmetic.Pick.cpos
#print axioms RichCircles.Cuts.Arithmetic.Pick.invert
#print axioms RichCircles.Cuts.Arithmetic.Pick.costQ
#print axioms RichCircles.Cuts.Arithmetic.Pick.half
#print axioms RichCircles.Cuts.Arithmetic.Pick.Maximal.deleted
#print axioms RichCircles.Cuts.Arithmetic.Pick.Maximal.high
#print axioms RichCircles.Cuts.Arithmetic.Pick.Maximal.smallBox
#print axioms RichCircles.Cuts.Arithmetic.Edge.miss
#print axioms RichCircles.Cuts.Arithmetic.Layout.marginals
#print axioms RichCircles.Cuts.Arithmetic.Layout.markLevel
#print axioms RichCircles.Cuts.Arithmetic.Layout.tailLevel
#print axioms RichCircles.Cuts.Arithmetic.Layout.localData
#print axioms RichCircles.Cuts.Arithmetic.Pick.portionNum
#print axioms RichCircles.Cuts.Arithmetic.Pick.portionSum
#print axioms RichCircles.Cuts.Arithmetic.Pick.subVol
#print axioms RichCircles.Cuts.Arithmetic.Pick.subTotal
#print axioms RichCircles.Cuts.Arithmetic.Pick.subUpper
#print axioms RichCircles.Cuts.Arithmetic.Pick.size0
#print axioms RichCircles.Cuts.Arithmetic.Pick.whole
#print axioms RichCircles.Cuts.Arithmetic.Pick.winner
#print axioms RichCircles.Cuts.Arithmetic.Pick.Winner.plus
#print axioms RichCircles.Cuts.Arithmetic.Pick.Winner.active
#print axioms RichCircles.Cuts.Arithmetic.Pick.Winner.den
#print axioms RichCircles.Cuts.Arithmetic.Pick.Winner.dominates
#print axioms RichCircles.Cuts.Arithmetic.Pick.Winner.maximal
#print axioms RichCircles.Cuts.Arithmetic.Pick.slack0
#print axioms RichCircles.Cuts.Arithmetic.Pick.existsLarge
#print axioms RichCircles.Cuts.Arithmetic.Pick.Maximal.halfCross
#print axioms RichCircles.Cuts.Arithmetic.Pick.Maximal.expand
#print axioms RichCircles.Cuts.Arithmetic.Mesh.key_eq
#print axioms RichCircles.Cuts.Arithmetic.Mesh.count1
#print axioms RichCircles.Cuts.Arithmetic.Mesh.floorBound
#print axioms RichCircles.Cuts.Arithmetic.Mesh.pos
#print axioms RichCircles.Cuts.Arithmetic.Mesh.tri
#print axioms RichCircles.Cuts.Arithmetic.Mesh.symm
#print axioms RichCircles.Cuts.Arithmetic.Mesh.fine
#print axioms RichCircles.Cuts.Arithmetic.Pick.retain
#print axioms RichCircles.Cuts.Arithmetic.Pick.gamma0
#print axioms RichCircles.Cuts.Arithmetic.Pick.gamma1
#print axioms RichCircles.Cuts.Arithmetic.Pick.Input.pos
#print axioms RichCircles.Cuts.Arithmetic.Pick.Input.initial
#print axioms RichCircles.Cuts.Arithmetic.Pick.choose
#print axioms RichCircles.Cuts.Arithmetic.Pick.Choice.injZ
#print axioms RichCircles.Cuts.Arithmetic.Pick.Choice.injU
#print axioms RichCircles.Cuts.Arithmetic.Pick.Choice.edge
#print axioms RichCircles.Cuts.Arithmetic.Pick.Choice.realize
#print axioms RichCircles.Cuts.Arithmetic.Pick.Choice.upper
#print axioms RichCircles.Cuts.Arithmetic.Pick.Choice.maxGraph
#print axioms RichCircles.Cuts.Arithmetic.Layout.normZ
#print axioms RichCircles.Cuts.Arithmetic.Layout.prodD
#print axioms RichCircles.Cuts.Arithmetic.Layout.ChartsAt.ce
#print axioms RichCircles.Cuts.Arithmetic.Layout.ChartsAt.pe
#print axioms RichCircles.Cuts.Arithmetic.Layout.ChartsAt.near
#print axioms RichCircles.Cuts.Arithmetic.Layout.ChartsAt.atLo
#print axioms RichCircles.Cuts.Arithmetic.Layout.ChartsAt.atHi
#print axioms RichCircles.Cuts.Arithmetic.Pick.factor0
#print axioms RichCircles.Cuts.Arithmetic.Pick.densityPower
#print axioms RichCircles.Cuts.Arithmetic.Pick.Choice.lower
#print axioms RichCircles.Cuts.Arithmetic.Pick.Choice.upperL
#print axioms RichCircles.Cuts.Arithmetic.Pick.Choice.sizePower
#print axioms RichCircles.Cuts.Arithmetic.Pick.Choice.qbound
#print axioms RichCircles.Cuts.Arithmetic.Pick.posPower
#print axioms RichCircles.Cuts.Arithmetic.Pick.state
#print axioms RichCircles.Cuts.Arithmetic.Pick.Choice.ratio
#print axioms RichCircles.Cuts.Arithmetic.Pick.Choice.pointBound
#print axioms RichCircles.Cuts.Arithmetic.Pick.Choice.Kbound
#print axioms RichCircles.Cuts.Arithmetic.Pick.Choice.partitionRate
#print axioms RichCircles.Cuts.Arithmetic.Layout.ChartsAt.comp
#print axioms RichCircles.Cuts.Arithmetic.Layout.ChartsAt.noId
#print axioms RichCircles.Cuts.Arithmetic.Layout.ChartsAt.regionCover
#print axioms RichCircles.Cuts.Arithmetic.Layout.ChartsAt.cost
#print axioms RichCircles.Cuts.Arithmetic.Pick.Run.right
#print axioms RichCircles.Cuts.Arithmetic.Pick.Run.fixed
#print axioms RichCircles.Cuts.Arithmetic.Pick.ramp
#print axioms RichCircles.Cuts.Arithmetic.Pick.tol0
#print axioms RichCircles.Cuts.Arithmetic.Pick.tol64
#print axioms RichCircles.Cuts.Arithmetic.Pick.tolLimit
#print axioms RichCircles.Cuts.Arithmetic.Pick.Run.accuracy
#print axioms RichCircles.Cuts.Arithmetic.Layout.incE
#print axioms RichCircles.Cuts.Arithmetic.Layout.incUnit
#print axioms RichCircles.Cuts.Arithmetic.Layout.ChartsAt.annulus
#print axioms RichCircles.Cuts.Arithmetic.Layout.ChartsAt.regionMem
#print axioms RichCircles.Cuts.Arithmetic.Layout.ChartsAt.mean
#print axioms RichCircles.Cuts.Arithmetic.Layout.ChartsAt.meanCost
#print axioms RichCircles.Cuts.Arithmetic.levelFloor
#print axioms RichCircles.Cuts.Arithmetic.minPattern
#print axioms RichCircles.Cuts.Arithmetic.integrate_floor
#print axioms RichCircles.Cuts.Arithmetic.Stage.rowEq
#print axioms RichCircles.Cuts.Arithmetic.Stage.colEq
#print axioms RichCircles.Cuts.Arithmetic.Stage.chooseBands
#print axioms RichCircles.Cuts.Arithmetic.Pick.Input.countRight
#print axioms RichCircles.Cuts.Arithmetic.Pick.step0
#print axioms RichCircles.Cuts.Arithmetic.Pick.step1
#print axioms RichCircles.Cuts.Arithmetic.Pick.original
#print axioms RichCircles.Cuts.Arithmetic.inf_eq
#print axioms RichCircles.Cuts.Arithmetic.infUnit
#print axioms RichCircles.Cuts.Arithmetic.inf_le
#print axioms RichCircles.Cuts.Arithmetic.Stage.bands
#print axioms RichCircles.Cuts.Arithmetic.Pick.Accurate.scale
#print axioms RichCircles.Cuts.Arithmetic.Pick.Accurate.existsReady
#print axioms RichCircles.Cuts.Arithmetic.Pick.bandLimit
#print axioms RichCircles.Cuts.Arithmetic.Pick.Run.models
#print axioms RichCircles.Cuts.Arithmetic.Reduction.Model.inactive
#print axioms RichCircles.Cuts.Arithmetic.Reduction.Model.integrals
#print axioms RichCircles.Cuts.Arithmetic.Pick.Accurate.sameS
#print axioms RichCircles.Cuts.Arithmetic.Pick.Accurate.sameF
#print axioms RichCircles.Cuts.Arithmetic.Pick.Run.separated
#print axioms RichCircles.Cuts.Arithmetic.Pick.Run.assertionA
#print axioms RichCircles.Cuts.Arithmetic.Pick.Run.uniform
#print axioms RichCircles.Cuts.Arithmetic.Pick.stepLimit
#print axioms RichCircles.Cuts.Arithmetic.Pick.Violation.growth
#print axioms RichCircles.Cuts.Arithmetic.Pick.Violation.many
#print axioms RichCircles.Cuts.Arithmetic.Pick.grow
#print axioms RichCircles.Cuts.Arithmetic.Pick.counterexamples
#print axioms RichCircles.Cuts.Arithmetic.Pick.assertionA_of_failure
#print axioms RichCircles.Cuts.Arithmetic.Reduction.Model.level
#print axioms RichCircles.Cuts.Arithmetic.Reduction.Model.weighted
#print axioms RichCircles.Cuts.Arithmetic.Reduction.Model.bothIntegrals
