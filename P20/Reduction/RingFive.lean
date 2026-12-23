module

public import P20.Reduction.AperyNG

@[expose] public section

namespace P20.NS
abbrev Ix5 := Fin 5
variable (S : NS) {p : Int} {x : Ix5 → Int} {l r : Ix5 → Nat}

structure RingFive (x : Ix5 → Int) (p : Int) : Prop where
  atom : ∀ i, S.Atom (x i)
  distinct : ∀ i j, x i=x j → i=j
  rows : ∀ i, S.Both (x (i+4)) (x (i+1)) (p+x i)

def RowFive (x : Ix5 → Int) (p : Int) (l r : Ix5 → Nat) :=
  ∀ i, p+x i=mult (x (i+4)) (l i)+mult (x (i+1)) (r i)

def Forward5 (l r : Ix5 → Nat) := ∀ i, l (i+2)<r i
def Back5 (l r : Ix5 → Nat) := ∀ i, r i<l (i+2)

theorem ringForbid (t : S.RingFive x p) (i j : Ix5)
    (a : j≠i+4) (b : j≠i+1) : ¬ S.Uses (p+x i) (x j) := by
  intro u
  have d := (t.rows i _ (t.atom j)).mp u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at d
  exact d.elim (fun e => a (t.distinct _ _ e)) (fun e => b (t.distinct _ _ e))

theorem propagateR (t : S.RingFive x p) (w : RowFive x p l r) (i : Ix5)
    (pos : 0<r (i+4)) (h : l (i+2)≤r i) : l (i+4)<r (i+2) := by
  apply Nat.lt_of_not_ge
  intro d
  have a := w i
  have b := w (i+2)
  have c := w (i+4)
  rw [(by decide : ∀ i : Ix5, i+2+4=i+1) i,(by decide : ∀ i : Ix5, i+2+1=i+3) i] at b
  rw [(by decide : ∀ i : Ix5, i+4+4=i+3) i,(by decide : ∀ i : Ix5, i+4+1=i) i] at c
  apply S.ringForbid t (i+4) (i+2) ((by decide : ∀ i : Ix5, i+2≠i+4+4) i) ((by decide : ∀ i : Ix5, i+2≠i+4+1) i)
  have m := S.add (S.diffMult (t.atom (i+1)).1 h) (S.diffMult (t.atom (i+3)).1 d)
  have n := S.add (S.mult_mem (t.atom (i+4)).1 (l i)) (S.usesPow (t.atom i) pos)
  exact S.via (S.add m n) (by omega)

theorem propagateL (t : S.RingFive x p) (w : RowFive x p l r) (i : Ix5)
    (pos : 0<l (i+3)) (h : r i≤l (i+2)) : r (i+3)<l i := by
  apply Nat.lt_of_not_ge
  intro d
  have a := w i
  have b := w (i+2)
  have c := w (i+3)
  rw [(by decide : ∀ i : Ix5, i+2+4=i+1) i,(by decide : ∀ i : Ix5, i+2+1=i+3) i] at b
  rw [(by decide : ∀ i : Ix5, i+3+4=i+2) i,(by decide : ∀ i : Ix5, i+3+1=i+4) i] at c
  apply S.ringForbid t (i+3) i ((by decide : ∀ i : Ix5, i≠i+3+4) i) ((by decide : ∀ i : Ix5, i≠i+3+1) i)
  have m := S.add (S.diffMult (t.atom (i+1)).1 h) (S.diffMult (t.atom (i+4)).1 d)
  have n := S.add (S.mult_mem (t.atom (i+3)).1 (r (i+2))) (S.usesPow (t.atom (i+2)) pos)
  exact S.via (S.add m n) (by omega)

theorem signRight (t : S.RingFive x p) (w : RowFive x p l r) (pos : ∀ i, 0<r i) :
    Forward5 l r ∨ Back5 l r := by
  by_cases f : Forward5 l r
  · exact .inl f
  right
  intro i
  apply Nat.lt_of_not_ge
  intro e
  apply f
  have step (j) (h : l (j+2)≤r j) : l (j+2+2)<r (j+2) := by
    rw [(by decide : ∀ j : Ix5, j+2+2=j+4) j]
    exact S.propagateR t w j (pos _) h
  have a := step i e
  have b := step _ (Nat.le_of_lt a)
  have c := step _ (Nat.le_of_lt b)
  have d := step _ (Nat.le_of_lt c)
  have g := step _ (Nat.le_of_lt d)
  intro j
  have or := (by decide : ∀ i j : Ix5, j=i+2 ∨ j=i+2+2 ∨ j=i+2+2+2 ∨ j=i+2+2+2+2 ∨ j=i+2+2+2+2+2) i j
  rcases or with h|h|h|h|h <;> subst j
  · exact a
  · exact b
  · exact c
  · exact d
  · exact g

theorem signLeft (t : S.RingFive x p) (w : RowFive x p l r) (pos : ∀ i, 0<l i) :
    Forward5 l r ∨ Back5 l r := by
  by_cases f : Back5 l r
  · exact .inr f
  left
  intro i
  apply Nat.lt_of_not_ge
  intro e
  apply f
  have step (j) (h : r j≤l (j+2)) : r (j+3)<l (j+3+2) := by
    rw [(by decide : ∀ j : Ix5, j+3+2=j) j]
    exact S.propagateL t w j (pos _) h
  have a := step i e
  have b := step _ (Nat.le_of_lt a)
  have c := step _ (Nat.le_of_lt b)
  have d := step _ (Nat.le_of_lt c)
  have g := step _ (Nat.le_of_lt d)
  intro j
  have or := (by decide : ∀ i j : Ix5, j=i+3 ∨ j=i+3+3 ∨ j=i+3+3+3 ∨ j=i+3+3+3+3 ∨ j=i+3+3+3+3+3) i j
  rcases or with h|h|h|h|h <;> subst j
  · exact a
  · exact b
  · exact c
  · exact d
  · exact g
end P20.NS
