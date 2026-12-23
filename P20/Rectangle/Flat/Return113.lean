module

public import P20.Rectangle.Flat.Height113

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem leftY113 (E : S.Level113 a b x y c p q k l d m R V T W r v t w) (dm : d≤m) : S.Uses (p+y) x := by
  apply Classical.byContradiction
  intro nx
  have f := E.f
  have := E.sum
  have := E.color
  have pa := S.leftPure113 E dm
  obtain ⟨s,j,qb,hj,_⟩ := S.leftB113 E dm
  have uy := S.usesDiff f.hj hj
  simp only [Uses,zeroMult] at uy
  have by0 : S.Uses (q+b) y := S.via (S.add (S.mult_mem f.ha.1 (s+1)) uy) (by omega)
  obtain ⟨u,h,py⟩ := S.extractak_ f.toFrame (E.hp.1.1.2 _ f.hj.1 f.hj.2.1)
    (S.rev111 (S.flip113 E).sum by0) nx (S.noLoop E.hp.1.1 _)
  simp [word5] at py
  have wd : S.F+b=word5 a b x y c (s+1+u) 0 0 (j-1) h := by
    have := predMult y hj
    simp only [word5,mult_split a (s+1),zeroMult];omega
  obtain ⟨_,_,_,pt⟩ := (S.gateWords108 f.toRect108).mp wd
  have cap := S.cut112 f E.top (by omega) (by omega) pt (by omega) (by omega)
  have nd := f.nd
  simp at nd
  by_cases le : w+1≤h
  · have := S.atomOnly f.hj a f.ha (S.via
      (S.add (S.mult_mem f.ha.1 u) (S.diffMult f.hk.1 le)) (by omega))
    omega
  have da := S.diffMult f.ha.1 (show u+1≤R by omega)
  rw [nextMult] at da
  have := S.pureLow112 f y f.hj (S.via (S.add da
    (S.diffMult f.hk.1 (show h≤w+1 by omega))) (by omega))
  omega

theorem leftC113 (E : S.Level113 a b x y c p q k l d m R V T W r v t w) (dm : d≤m) :
    q+c=mult x (k-1)+mult b t := by
  have := E.sum
  have := E.f.eq
  have := S.leftPure113 E dm
  have := predMult x (show 0<k by have := E.dm;have := E.f.wide;have := E.g.tall;omega)
  have top := E.top
  simp only [Point108,nextMult,zeroMult] at top
  rw [nextMult c] at *
  omega

end P20.NS
