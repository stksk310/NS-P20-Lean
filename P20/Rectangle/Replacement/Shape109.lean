module

public import P20.Rectangle.Replacement.Opp109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h : Nat}

theorem midOne109 (f : S.Frame z b x y w) (cy : S.Critical y (l+1))
    (swap : x+y=mult z (u+1)+mult w (v+1)) (hp : S.P p) (mid : p+p=S.F)
    (pw : p+w=mult b h) (s : S.Strip109 x y w (p+z) k l 0 j n) : j≤1 := by
  by_cases small : j≤1
  · exact small
  have t := s.eq
  simp only [xyz109,zeroMult,Int.zero_add] at t
  have nd := f.nd
  simp at nd
  have yz : ¬S.Uses (p+y) z := S.opposite mid
    (S.via (S.add ((S.stripTail109 s f.hi f.hj f.hk).2.2 (by omega)) f.hk.1) (by omega))
  have yx : ¬S.Uses (p+y) x := by
    apply S.opposite mid
    have d0 := S.diffMult f.hj.1 (show 1+1≤j by omega)
    simp only [nextMult,zeroMult] at d0
    rw [nextMult z] at swap
    exact S.via (S.add (S.add d0 (S.mult_mem f.hk.1 n))
      (S.add (S.mult_mem f.ha.1 u) (S.mult_mem f.hk.1 (v+1)))) (by omega)
  have narrow : S.Narrow109 b w w (p+y) := by
    intro d0 hd g
    rcases f.gen d0 hd with rfl|rfl|rfl|rfl|rfl
    · exact (yx g).elim
    · exact (yz g).elim
    · exact .inl rfl
    · exact (S.noLoop hp.1 _ g).elim
    exact .inr (.inl rfl)
  obtain ⟨B,H,T,r⟩ := S.narrowTri109 (hp.1.2 _ f.hj.1 f.hj.2.1) narrow
  unfold xyz109 at r
  rw [Int.add_assoc,←mult_split] at r
  have hb : B<h := by
    apply Nat.lt_of_not_ge
    intro ge
    have use : S.Uses y w :=
      S.via (S.add (S.diffMult f.hx.1 ge) (S.mult_mem f.hk.1 (H+T))) (by omega)
    have := S.atomOnly f.hj _ f.hk use
    omega
  have hn : H+T<n := by
    apply Nat.lt_of_not_ge
    intro ge
    have use : S.Uses (mult y (j+1)) z := by
      unfold Uses
      rw [nextMult]
      exact S.via (S.add (S.mult_mem f.hx.1 B) (S.diffMult f.hk.1 ge)) (by omega)
    have := S.shortSingle cy (show j+1<l+1 by have := s.ny;omega) _ f.ha use
    omega
  have g := S.diffMult f.hk.1 (show H+T+1≤n by omega)
  rw [nextMult] at g
  have use : S.Uses (mult w n) y := S.via (S.add (S.diffMult f.hx.1 (Nat.le_of_lt hb)) g) (by omega)
  have := s.pure _ f.hj use
  omega
end P20.NS
