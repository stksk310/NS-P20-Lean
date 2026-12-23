module

public import P20.Rectangle.Flat.Width113

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem balanced113 : Balanced112 := by
  intro S L G big vis a b x y c k l d m R V T W p q D dm ll pc qc
  obtain ⟨r,v,high,rv,_⟩ := S.stairHigh108 D.f
  obtain ⟨t,w,top,tw,_⟩ := S.stairHigh108 D.g
  have E : S.Level113 a b x y c p q k l d m R V T W r v t w :=
    ⟨D,dm,ll,pc,qc,high,top,rv,tw,S.colors112 D.toDouble112 high top⟩
  by_cases le : d≤m
  · exact S.leftClosed113 E le
  obtain ⟨_,_,_,_,_,_,B⟩ := S.block113 E
  have := S.full113 B (by omega)
  have := S.width113 B (by omega)
  omega

theorem final113 (y0 : After108) (a0 : AlignedVisible107) (e0 : ExchangeCase) : P20.Goal :=
  final112 balanced113 y0 a0 e0

end P20.NS
