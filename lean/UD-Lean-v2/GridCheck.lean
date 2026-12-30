module

import RichCircles.GridUniform
import RichCircles.GridLimit
import RichCircles.GridBridge
import RichCircles.GridMismatch
import RichCircles.GridOrders

open RichCircles.Cuts
-- Use the following output to distinguish data from conclusions.
#print Series
#print System
#print System.S
#print System.F
#print Site.S
#print Site.F
#print Budget.error
#check Jump.uniform
#check System.uniformUpper
#check Budget.uniform
#check System.both
#check System.doubleBound
#check Series.uniform
#check Series.uniformLittleO
#check Budget.realCuts
#check Series.growth
#check Series.doubleLimit
#check Series.assertionA

#print axioms Jump.uniform
#print axioms System.uniformUpper
#print axioms Budget.uniform
#print axioms System.both
#print axioms Series.uniform
#print axioms Series.growth
#print axioms Series.doubleLimit
#print axioms Series.assertionA
#print axioms Series.uniformLittleO
#print axioms Budget.realCuts
