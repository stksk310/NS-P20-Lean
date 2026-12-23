module

public import P20.TwoColour.Pair134
public import P20.TwoColour.BridgeMid128

@[expose] public section

/-! E134 (S5): midpoint partner pruned by the empty column.  `perm[c]` is the atom of the single
    colour equal to atom `c` of the midpoint colour (`permFrames`); the midpoint's pure column
    (atom 1) is full, so it is not the single colour's empty column. -/
namespace P20.Chk

def keepM (u : Nat) (perm : List Nat) : Bool := (empties u).any fun e => perm.getD 1 0 != e

theorem keepM_of {α : Type} (u : Nat) (perm : List Nat) (f1 f2 : Nat → α) (full : α → Prop)
    (hA : ∀ c, c < 5 → f2 c = f1 (perm.getD c 0))
    (E1 : ∃ e, e ∈ empties u ∧ ¬ full (f1 e)) (F2 : full (f2 1)) : keepM u perm = true := by
  obtain ⟨e1, m1, n1⟩ := E1
  unfold keepM
  rw [List.any_eq_true]
  refine ⟨e1, m1, ?_⟩
  have a1 : perm.getD 1 0 ≠ e1 := fun h => n1 (by rw [← h, ← hA 1 (by omega)]; exact F2)
  simp only [bne_iff_ne, ne_eq]
  exact a1

end P20.Chk
