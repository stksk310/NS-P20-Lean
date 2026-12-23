module

public import P20.SingleCell.Norm123

@[expose] public section

/-! Renaming i, j, k: the Cell88 setting is symmetric and the table is permuted. -/
namespace P20.Chk
open P20 P20.NS

variable {S : NS} {a x i j k p : Int}

theorem permCell (C : Cell88 S a x i j k p) (n : Nat) (hn : n < 6) :
    ∃ i' j' k', Cell88 S a x i' j' k' p ∧
      tabOf S a x i' j' k' p (S.F - p) = permTab (perms.getD n []) (tabOf S a x i j k p (S.F - p)) := by
  have mk : ∀ {i' j' k'}, S.Frame a x i' j' k' → Cell88 S a x i' j' k' p := fun fr =>
    ⟨C.asym, fr, C.hp, C.mid, C.cell, C.onlyP, C.onlyQ, C.kx, C.no⟩
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨i, j, k, C, rfl⟩
  · exact ⟨i, k, j, mk (S.swapJK C.fr), rfl⟩
  · exact ⟨j, i, k, mk (S.swapIJ C.fr), rfl⟩
  · exact ⟨j, k, i, mk (S.swapJK (S.swapIJ C.fr)), rfl⟩
  · exact ⟨k, i, j, mk (S.swapIJ (S.swapJK C.fr)), rfl⟩
  · exact ⟨k, j, i, mk (S.swapIJ (S.swapJK (S.swapIJ C.fr))), rfl⟩

end P20.Chk
