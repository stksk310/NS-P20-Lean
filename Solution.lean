module

public import P20

public section

/-!
# The proved statement

The definitions are in `P20/Statement/Textbook144.lean`, the proof is `P20.problem20` in `P20/Main.lean`.
-/

/-- The theorem stated in `Challenge.lean`. -/
theorem Textbook.type_le_five (S : NumSemigroup) (five : S.EmbDim 5) (ng : S.NearlyGorenstein)
    (t : Nat) (type : S.HasType t) : t ≤ 5 ∧ (t = 5 → S.AlmostSymmetric) :=
  P20.problem20 S five ng t type
