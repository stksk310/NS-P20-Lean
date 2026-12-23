module

public import P20.Rectangle.Complement.Tall112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem midCorner112 {L G} (big : S.LargeAS L G)
    (E : S.Edge112 a b x y c p p k l e n R V T W r v w) : False := by
  by_cases lt : e<n
  · exact S.midTall112 E lt
  have f := E.f
  have nd := f.nd
  simp at nd
  have := f.wide
  have := E.g.wide
  have := E.ww
  have := E.rv
  have := E.pos
  obtain ⟨v1,v0,nc⟩ := S.midLeft112 E
  have py := S.right112 E (by omega)
  have w0 : w-1=0 := by
    by_cases h0 : 0<w-1
    · have use := S.usesDiff f.hk h0
      simp only [Uses,zeroMult] at use
      exact (nc (S.via (S.add (S.add (S.mult_mem f.hi.1 (k-2)) f.hx.1)
        use) (by omega))).elim
    omega
  rw [w0,zeroMult] at py
  have k0 : 2<k := by
    by_cases h0 : k=2
    · rw [show k-2=0 by omega,zeroMult] at py
      exact (big.no _ _ f.hx f.hj (by rw [←show p=b-y by omega];exact E.hp.1)).elim
    omega
  have px := S.left112 E
  rw [show v-1=0 by omega,zeroMult] at px
  have n0 : min e n-2=0 := by
    by_cases h0 : 0<min e n-2
    · have ux := S.usesDiff f.hi (show 0<k-2 by omega)
      have uy := S.usesDiff f.hj h0
      simp only [Uses,zeroMult] at ux uy
      exact (S.rev111 E.sum (a:=y) (b:=x) (S.via (S.add ux f.hx.1) (by omega))
        (S.via (S.add uy (S.mult_mem f.ha.1 (r+1))) (by omega))).elim
    omega
  rw [n0,zeroMult] at px
  have qb := S.back112 E (by omega)
  rw [show l-(min e n-1+e)=0 by omega,zeroMult,v0] at qb
  simp only [nextMult,zeroMult] at qb
  have := S.atomOnly f.hx x f.hi (S.via (S.add (S.diffMult f.ha.1
    (show r+1≤R by omega)) f.hk.1) (by omega))
  omega

theorem midUse112 {L G} (big : S.LargeAS L G)
    (D : S.Duo112 a b x y c p p k l d e n m R V T W) : S.Uses (p+c) b := by
  apply Classical.byContradiction
  intro no
  obtain ⟨hd,hm,pos⟩ := S.align112 D no
  subst d m
  obtain ⟨_,_,_,E⟩ := S.makeEdge112 D pos no
  exact S.midCorner112 big E

end P20.NS
