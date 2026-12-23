module

public import P20.Assembly.Final132
public import P20.Statement.Textbook144
public import P20.LastCases.NNFinal138
public import P20.LastCases.MNFinal138

@[expose] public section

/-!
# E138N Final138: Problem 20

`P20.Goal` without hypotheses, and the same statement in textbook form (E144S).
-/
namespace P20

/-- **Problem 20**: a five-generated nearly Gorenstein numerical semigroup has type at most five,
and at most four when it is not almost symmetric. -/
theorem p20 : P20.Goal := NS.goal132 E138.nn129 E138.mn129

theorem problem20 : Textbook.Problem20 := Textbook.goal_iff.mp p20

theorem problem20' : Textbook.Problem20' := Textbook.goal_iff'.mp p20

end P20
