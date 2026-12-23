module

public import P20.SingleCell.Norm123
public import P20.SingleCell.FormA125

@[expose] public section

/-! From the residual selections of E88 to the forms of E125H. -/
namespace P20.Chk
open P20 P20.NS

variable {S : NS}

theorem rowWord1 {atom : Nat → Int} {p q : Int} {r c : Nat}
    (h : ∃ cs, RowWord atom p q r [c] cs) :
    ∃ A : Int, 1 ≤ A ∧ sideVal p q (decide (5 ≤ r)) + atom (r % 5) = A * atom c := by
  obtain ⟨cs, hl, hp, he⟩ := h
  match cs, hl with
  | [A], _ => exact ⟨A, hp A (by simp), by simpa using he⟩

theorem rowWord2 {atom : Nat → Int} {p q : Int} {r c d : Nat}
    (h : ∃ cs, RowWord atom p q r [c, d] cs) :
    ∃ A B : Int, 1 ≤ A ∧ 1 ≤ B ∧ sideVal p q (decide (5 ≤ r)) + atom (r % 5) = A * atom c + B * atom d := by
  obtain ⟨cs, hl, hp, he⟩ := h
  match cs, hl with
  | [A, B], _ => exact ⟨A, B, hp A (by simp), hp B (by simp), by simpa using he⟩

theorem rowWord3 {atom : Nat → Int} {p q : Int} {r c d e : Nat}
    (h : ∃ cs, RowWord atom p q r [c, d, e] cs) :
    ∃ A B D : Int, 1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ D ∧
      sideVal p q (decide (5 ≤ r)) + atom (r % 5) = A * atom c + B * atom d + D * atom e := by
  obtain ⟨cs, hl, hp, he⟩ := h
  match cs, hl with
  | [A, B, D], _ => exact ⟨A, B, D, hp A (by simp), hp B (by simp), hp D (by simp), by simp at he; omega⟩

variable {a x i j k : Int}

theorem onlyOf (fr : S.Frame a x i j k) (v : Int) (R : Row) (hR : U5 S a x i j k v = R) (z : Int)
    (hz : S.Atom z) (u : S.Uses v z) : ∃ c, c < 5 ∧ bget R c = true ∧ z = atomF a x i j k c := by
  obtain ⟨c, hc, rfl⟩ := atomF_cover S fr z hz
  exact ⟨c, hc, hR ▸ (bget_U5 S v c hc).mpr u, rfl⟩

theorem usesOf (v : Int) (R : Row) (hR : U5 S a x i j k v = R) (c : Nat) (hc : c < 5)
    (hb : bget R c = true) : S.Uses v (atomF a x i j k c) := (bget_U5 S v c hc).mp (hR ▸ hb)

end P20.Chk
