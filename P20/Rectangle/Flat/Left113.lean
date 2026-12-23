module

public import P20.Rectangle.Flat.Return113

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem leftClosed113 (E : S.Level113 a b x y c p q k l d m R V T W r v t w) (dm : d≤m) : False := by
  have := S.leftMid113 E dm
  subst q
  have f := E.f
  have := E.dm
  have := f.wide
  have := E.g.tall
  have := E.tw
  obtain ⟨s,j,pb,hj,jl⟩ := S.leftB113 E dm
  obtain ⟨_,_,_,cx,_⟩ := S.left113 E dm
  have pc := S.leftC113 E dm
  obtain ⟨u,z,px⟩ := S.extractax_ f.toFrame (E.hp.1.1.2 _ f.hi.1 f.hi.2.1)
    (S.noLoop E.hp.1.1 _) (S.rev111 E.sum (S.leftY113 E dm)) (S.rev111 E.sum cx)
  simp [word5] at px
  have nd := f.nd
  simp at nd
  have zt : z<t := by
    by_cases le : t≤z
    · have := predMult x (show 0<k by omega)
      have := S.shortSingle f.xcrit (show k<k+1 by omega) c f.hk
        (S.via (S.add (S.mult_mem f.ha.1 u) (S.diffMult f.hx.1 le)) (by omega))
      omega
    omega
  by_cases le : s+1≤u
  · have ok : S.Touch108 b y x j 1 := by
      simp only [Touch108,nextMult,zeroMult]
      exact S.via (S.add (S.diffMult f.ha.1 le) (S.mult_mem f.hx.1 z)) (by omega)
    have := (S.flatIff108 E.g E.gl hj (by omega)).mp ok
    omega
  have db := S.diffMult f.hx.1 (show z+1≤T by omega)
  rw [nextMult] at db
  have := S.pureLow112 E.g x f.hi (S.via (S.add (S.add db (S.mult_mem f.hj.1 j))
    (S.diffMult f.ha.1 (show u≤s+1 by omega))) (by omega))
  omega

end P20.NS
