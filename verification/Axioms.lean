module

public import Solution

/-! Prints the final statements and the axioms they depend on. Run: `lake env lean verification/Axioms.lean` -/
#print P20.Goal
#print Textbook.Problem20
#check (P20.p20 : P20.Goal)
#check (P20.problem20 : Textbook.Problem20)
#check (P20.problem20' : Textbook.Problem20')
#check @Textbook.type_le_five
#print axioms Textbook.type_le_five
#print axioms P20.p20
#print axioms P20.problem20
#print axioms P20.problem20'
#print axioms Textbook.goal_iff
#print axioms Textbook.Examples.sharp
