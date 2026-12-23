module

public import P20.Rectangle.Complement.Parity112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem noTwo112 (E : S.Two112 a b x y c p q k l e R T W r w) : False := by
  obtain ⟨i,j,s,h,ik,jl,hh,sp,pure,eq,qc,pt⟩ := S.base112 E
  obtain ⟨hi,len,sk,slope⟩ := S.slope112 E ik hh pure eq pt
  obtain ⟨w0,lt,le,h0⟩ := S.unit112 E ik eq pure hi hh slope
  subst w
  by_cases small : j=2
  · subst j
    exact S.even112 E qc (by omega) (by omega)
  rw [show h=s+1+1 by omega] at eq
  exact S.odd112 E eq (by omega) (by omega) sp (by omega)

theorem noLongCorner112 (E : S.Edge112 a b x y c p q k l e n R V T W r v w)
    (ne : n≤e) (qc : S.Uses (q+c) b) : False := by
  have := S.shortEnd112 E ne qc
  subst n
  obtain ⟨v0,vw,diag⟩ := S.zero112 E qc
  subst V v
  exact S.noTwo112 ⟨E,diag,qc⟩

theorem longMid112 {L G} (big : S.LargeAS L G)
    (D : S.Duo112 a b x y c p q k l k e n m R V T W)
    (ne : n≤e) : p=q := by
  have side {p q} (A : S.Duo112 a b x y c p q k l k e n m R V T W)
      (no : ¬ S.Uses (p+c) b) : False := by
    obtain ⟨_,hm,pos⟩ := S.align112 A no
    subst m
    obtain ⟨r,v,w,E⟩ := S.makeEdge112 A pos no
    by_cases qc : S.Uses (q+c) b
    · exact S.noLongCorner112 E ne qc
    have := S.corner112 A no
    have := S.corner112 (S.mirror112 A) qc
    have := show p=q by omega
    subst q
    exact no (S.midUse112 big A)
  exact S.twin112 D ne (Classical.byContradiction (side D))
    (Classical.byContradiction (side (S.mirror112 D)))

end P20.NS
