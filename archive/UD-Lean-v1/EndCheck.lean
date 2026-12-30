import EndAll

/- The definitions, the proof of the original target and the count of all centres. -/
#print RichCircles.Rich
#print RichCircles.RichCircleBound
#print RichCircles.richCircleBound
#check RichCircles.allRichCentres
#print axioms RichCircles.richCircleBound
#print axioms RichCircles.allRichCentres

/- Selected intermediate results and the new proof declarations. -/
#check RichCircles.Cuts.Arithmetic.Pick.Run.assertionA
#check RichCircles.Cuts.Arithmetic.Pick.assertionA_of_failure

#check RichCircles.Split.twoForms
#check RichCircles.Split.annihilateChord
#check RichCircles.Split.ratioSum
#check RichCircles.Split.ratioZero
#check RichCircles.Split.chordDependence
#check RichCircles.Split.boundedMinimal
#check RichCircles.Split.sixAnchorsOfRelationLaw
#check RichCircles.Split.degreeChord
#check RichCircles.Split.degreeDisc
#check RichCircles.Split.discNonzero
#check RichCircles.Split.evalChord
#check RichCircles.Split.evalDiscZero
#check RichCircles.Split.pairAway
#check RichCircles.Split.removeExceptional
#check RichCircles.Split.lawFromStable
#check RichCircles.Split.sixAnchorsOfRootChoice
#check RichCircles.Split.discSplit
#check RichCircles.Split.restNonzero
#check RichCircles.Split.otherNonzero
#check RichCircles.Split.independentDiscs
#check RichCircles.Split.buildTower
#check RichCircles.Split.sixTower
#check RichCircles.Split.transferW
#check RichCircles.Split.differencesSquare
#check RichCircles.Split.W_eq_four
#check RichCircles.Split.transferRatio
#check RichCircles.Split.mapRatio
#check RichCircles.Split.independentRoots
#check RichCircles.Split.chordRelationLaw
#check RichCircles.Split.sixAnchors
#check RichCircles.Split.noLargeRotations
#check RichCircles.Split.powerBound
#check RichCircles.Split.topDegree
#check RichCircles.Split.topNe
#check RichCircles.Split.cutDegree
#check RichCircles.Split.leading
#check RichCircles.Split.onCurve
#check RichCircles.Split.zeroBound
#check RichCircles.Split.avoidCurve
#check RichCircles.Split.reduce
#check RichCircles.Split.bcard
#check RichCircles.Split.extend
#check RichCircles.Split.select
#check RichCircles.Split.fan
#check RichCircles.Split.other
#check RichCircles.Split.upperPoint
#check RichCircles.Split.spread
#check RichCircles.Split.raw
#check RichCircles.Split.sizeEdgeP
#check RichCircles.Split.sizeEdgeQ
#check RichCircles.Split.plentiful
#check RichCircles.Split.extract
#check RichCircles.Cuts.Arithmetic.Finish.basic
#check RichCircles.Cuts.Arithmetic.Finish.local1
#check RichCircles.Cuts.Arithmetic.Finish.local2
#check RichCircles.Cuts.Arithmetic.Finish.ExpansionData.control
#check RichCircles.Cuts.Arithmetic.Finish.ExpansionData.individual
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.unit
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.meas
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.eqF
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.absBit
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.proofErr
#check RichCircles.Cuts.Arithmetic.Finish.ExpansionData.calcRare
#check RichCircles.Cuts.Arithmetic.Finish.ExpansionData.rare
#check RichCircles.Cuts.Arithmetic.Finish.onEdges
#check RichCircles.Cuts.Arithmetic.Finish.exchange
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.failInt
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.W0
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.J0
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.F0
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.wr
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.errors
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.wInt
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.jInt
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.uInt
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.coBound
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.perEdge
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.integrateGap
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.deviation
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.signed
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.path
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.integrateStar
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.firstStar
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.secondStar
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.Y0
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.Z0
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.coTotal
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.avgAbs
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.formulaS
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.total
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.atQ
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.atP
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.zeroBase
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.atCenter
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.atPoint
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.ratio0
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.cover
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.valDiv
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.valAbs
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.lower
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.singleException
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.gapTotal
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.cuts
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.median
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.err0
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.meanError
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.coSmall
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.estimate
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.mostly
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.residual
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.limits
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.entry
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.rectangle
#check RichCircles.Cuts.Arithmetic.Finish.SiteData.noGraph
#check RichCircles.Cuts.Arithmetic.Finish.leftGrowth
#check RichCircles.Cuts.Arithmetic.Finish.room
#check RichCircles.Cuts.Arithmetic.Finish.negligible
#check RichCircles.Cuts.Arithmetic.Finish.rateZero
#check RichCircles.Cuts.Arithmetic.Finish.impossible

#print axioms RichCircles.Split.twoForms
#print axioms RichCircles.Split.annihilateChord
#print axioms RichCircles.Split.ratioSum
#print axioms RichCircles.Split.ratioZero
#print axioms RichCircles.Split.chordDependence
#print axioms RichCircles.Split.boundedMinimal
#print axioms RichCircles.Split.sixAnchorsOfRelationLaw
#print axioms RichCircles.Split.degreeChord
#print axioms RichCircles.Split.degreeDisc
#print axioms RichCircles.Split.discNonzero
#print axioms RichCircles.Split.evalChord
#print axioms RichCircles.Split.evalDiscZero
#print axioms RichCircles.Split.pairAway
#print axioms RichCircles.Split.removeExceptional
#print axioms RichCircles.Split.lawFromStable
#print axioms RichCircles.Split.sixAnchorsOfRootChoice
#print axioms RichCircles.Split.discSplit
#print axioms RichCircles.Split.restNonzero
#print axioms RichCircles.Split.otherNonzero
#print axioms RichCircles.Split.independentDiscs
#print axioms RichCircles.Split.buildTower
#print axioms RichCircles.Split.sixTower
#print axioms RichCircles.Split.transferW
#print axioms RichCircles.Split.differencesSquare
#print axioms RichCircles.Split.W_eq_four
#print axioms RichCircles.Split.transferRatio
#print axioms RichCircles.Split.mapRatio
#print axioms RichCircles.Split.independentRoots
#print axioms RichCircles.Split.chordRelationLaw
#print axioms RichCircles.Split.sixAnchors
#print axioms RichCircles.Split.noLargeRotations
#print axioms RichCircles.Split.powerBound
#print axioms RichCircles.Split.topDegree
#print axioms RichCircles.Split.topNe
#print axioms RichCircles.Split.cutDegree
#print axioms RichCircles.Split.leading
#print axioms RichCircles.Split.onCurve
#print axioms RichCircles.Split.zeroBound
#print axioms RichCircles.Split.avoidCurve
#print axioms RichCircles.Split.reduce
#print axioms RichCircles.Split.bcard
#print axioms RichCircles.Split.extend
#print axioms RichCircles.Split.select
#print axioms RichCircles.Split.fan
#print axioms RichCircles.Split.other
#print axioms RichCircles.Split.upperPoint
#print axioms RichCircles.Split.spread
#print axioms RichCircles.Split.raw
#print axioms RichCircles.Split.sizeEdgeP
#print axioms RichCircles.Split.sizeEdgeQ
#print axioms RichCircles.Split.plentiful
#print axioms RichCircles.Split.extract
#print axioms RichCircles.Cuts.Arithmetic.Finish.basic
#print axioms RichCircles.Cuts.Arithmetic.Finish.local1
#print axioms RichCircles.Cuts.Arithmetic.Finish.local2
#print axioms RichCircles.Cuts.Arithmetic.Finish.ExpansionData.control
#print axioms RichCircles.Cuts.Arithmetic.Finish.ExpansionData.individual
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.unit
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.meas
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.eqF
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.absBit
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.proofErr
#print axioms RichCircles.Cuts.Arithmetic.Finish.ExpansionData.calcRare
#print axioms RichCircles.Cuts.Arithmetic.Finish.ExpansionData.rare
#print axioms RichCircles.Cuts.Arithmetic.Finish.onEdges
#print axioms RichCircles.Cuts.Arithmetic.Finish.exchange
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.failInt
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.W0
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.J0
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.F0
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.wr
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.errors
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.wInt
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.jInt
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.uInt
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.coBound
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.perEdge
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.integrateGap
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.deviation
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.signed
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.path
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.integrateStar
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.firstStar
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.secondStar
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.Y0
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.Z0
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.coTotal
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.avgAbs
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.formulaS
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.total
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.atQ
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.atP
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.zeroBase
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.atCenter
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.atPoint
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.ratio0
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.cover
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.valDiv
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.valAbs
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.lower
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.singleException
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.gapTotal
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.cuts
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.median
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.err0
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.meanError
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.coSmall
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.estimate
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.mostly
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.residual
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.limits
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.entry
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.rectangle
#print axioms RichCircles.Cuts.Arithmetic.Finish.SiteData.noGraph
#print axioms RichCircles.Cuts.Arithmetic.Finish.leftGrowth
#print axioms RichCircles.Cuts.Arithmetic.Finish.room
#print axioms RichCircles.Cuts.Arithmetic.Finish.negligible
#print axioms RichCircles.Cuts.Arithmetic.Finish.rateZero
#print axioms RichCircles.Cuts.Arithmetic.Finish.impossible
