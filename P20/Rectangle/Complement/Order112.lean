module

public import P20.Rectangle.Complement.Center112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem longClosed112 {L G} (big : S.LargeAS L G)
    (D : S.Duo112 a b x y c p q k l k e n m R V T W) (ne : n≤e) : False := by
  have := S.longMid112 big D ne
  subst q
  have use := S.midUse112 big D
  obtain ⟨r,v,high,rv,_,pure⟩ := S.stairHigh108 D.f
  obtain ⟨t,w,top,_⟩ := S.stairHigh108 D.g
  obtain ⟨j,jl,pa,pb⟩ := S.long112 D ne use high
  have center : S.Center112 a b x y c p k l e n m R V T W r v t w j :=
    ⟨D,ne,use,high,top,rv,S.colors112 D.toDouble112 high top,pure,jl,pa,pb⟩
  have := (S.centerPos112 center).2
  subst m
  exact S.noCenter112 center

theorem order112 {L G} (big : S.LargeAS L G)
    (D : S.Duo112 a b x y c p q k l d e n m R V T W) : e<n ∨ (e=n ∧ d<k) := by
  rcases S.diagonal108 D.f.toRect108 D.f.dx D.g.dx with hd|hn
  · subst d
    by_cases le : n≤e
    · exact (S.longClosed112 big D le).elim
    omega
  have := (S.endRange108 D.f.toRect108 D.f.dx).2
  have he := (S.endRange108 (S.flipAxis108 D.f.toRect108) D.f.ey).2
  by_cases hd : d=k
  · subst d
    by_cases le : n≤e
    · exact (S.longClosed112 big D le).elim
    omega
  omega

end P20.NS
