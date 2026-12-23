module

public import P20.Rectangle.Flat.Branch113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z v A a b c x d : Int}

theorem cut113 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (f : S.Triad113 a b c x d A) (n : S.inp g A=3) : ¬ S.mem (S.F-A+d-A) := by
  intro m
  obtain ⟨i,_,mi,_,_,le,_⟩ := S.lightPair113 t vis nc f n
  have hi : S.Atom i := by
    rcases mi with rfl|rfl|rfl
    · exact f.ha
    · exact f.hx
    exact f.hi
  have use (j) (hj : S.Atom j) (mj : j=a ∨ j=b ∨ j=c) :
      S.Uses (S.F-A+d+i) j :=
    S.via (S.add m (((f.rows j hj).mpr mj).1.2 _ hi.1 hi.2.1)) (by omega)
  have nd := f.nd
  simp at nd
  have := S.occThree113 t f.ha f.hx f.hi (use a f.ha (.inl rfl))
    (use b f.hx (.inr (.inl rfl))) (use c f.hi (.inr (.inr rfl)))
    (by omega) (by omega) (by omega)
  omega

theorem cutX113 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (f : S.Triad113 a b c x d A) (n : S.inp g A=3)
    (w : S.Single (S.F-A+d) x) :
    ∃ m k, 0<m ∧ m<k ∧ S.F-A+d=mult x m ∧ A=mult x k ∧ S.Critical x (k+1) := by
  obtain ⟨mem,pos,_⟩ := S.common113 t f
  obtain ⟨m,u⟩ := S.onlyMult mem w
  obtain ⟨_,_,k,cx,v⟩ := (S.entryIff f.hj).mp (S.triEntry113 f f.ha (.inl rfl))
  rw [Int.sub_add_cancel] at v
  refine ⟨m,k,?_,?_,u,v,cx⟩
  · cases m with
    | zero => simp at u;omega
    | succ => omega
  exact Nat.lt_of_not_ge fun h =>
    S.cut113 t vis nc f n (S.via (S.diffMult f.hj.1 h) (by omega))
end
end P20.NS
