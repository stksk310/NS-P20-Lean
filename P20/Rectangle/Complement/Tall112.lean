module

public import P20.Rectangle.Complement.Edge112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem back112 (E : S.Edge112 a b x y c p q k l e n R V T W r v w)
    (le : min e n-1+e≤l) :
    q+b=mult y (l-(min e n-1+e))+mult a R+mult c (V+1) := by
  have := E.sum
  have := E.f.eq
  have := E.pc
  have low := E.f.low
  have dx := predMult x (show 0<k by have := E.f.wide;omega)
  have dy := mult_split y (l-(min e n-1+e)) (min e n-1+e)
  rw [Nat.sub_add_cancel le,mult_split] at dy
  simp only [Point108,nextMult,zeroMult] at low ⊢
  omega

theorem midLeft112 (E : S.Edge112 a b x y c p p k l e n R V T W r v w) :
    v=1 ∧ V=0 ∧ ¬S.Uses (p+y) c := by
  have f := E.f
  have := f.wide
  have := f.tall
  have := E.g.wide
  have := E.rv
  have pc := E.pc
  have ux := S.usesDiff f.hi (show 0<k-1 by omega)
  have uy := S.usesDiff f.hj (show 0<min e n-1 by omega)
  simp only [Uses,zeroMult] at ux uy
  have nx := S.rev111 E.sum (a:=c) (b:=x)
    (S.via (S.add ux (S.mult_mem f.hj.1 (min e n-1))) (by omega))
  have ny := S.rev111 E.sum (a:=c) (b:=y)
    (S.via (S.add uy (S.mult_mem f.hi.1 (k-1))) (by omega))
  by_cases h0 : 0<v-1
  · have use := S.usesDiff f.hk h0
    simp only [Uses,zeroMult] at use
    have := S.left112 E
    exact (nx (S.via (S.add (S.add (S.mult_mem f.hj.1 (min e n-2))
      (S.mult_mem f.ha.1 (r+1))) use) (by omega))).elim
  exact ⟨by omega,by omega,ny⟩

theorem midTall112 (E : S.Edge112 a b x y c p p k l e n R V T W r v w)
    (lt : e<n) : False := by
  have f := E.f
  have nd := f.nd
  simp at nd
  have := f.wide
  have := f.tall
  have := E.pos
  have le : min e n-1+e≤l := by omega
  have qb := S.back112 E le
  have use := S.usesDiff f.hj (show 0<l-(min e n-1+e) by omega)
  simp only [Uses,zeroMult] at use
  have nb := S.rev111 E.sum (a:=b) (b:=y) (S.via (S.add use
    (S.add (S.mult_mem f.ha.1 R) (S.mult_mem f.hk.1 (V+1)))) (by omega))
  obtain ⟨_,v0,nc⟩ := S.midLeft112 E
  have hp := E.hp.1.1
  obtain ⟨s,i,eq⟩ := S.extractai_ f.toFrame (hp.2 _ f.hj.1 f.hj.2.1)
    nb (S.noLoop hp _) nc
  simp [word5] at eq
  have pc := E.pc
  rw [show min e n=e by omega] at pc
  have dy := predMult y (show 0<e by omega)
  have he := (S.endRange108 (S.flipAxis108 f.toRect108) f.ey).2
  by_cases ge : k-1≤i
  · have := S.shortSingle f.ycrit (show e<l+1 by omega) c f.hk
      (S.via (S.add (S.mult_mem f.ha.1 s) (S.diffMult f.hi.1 ge)) (by omega))
    omega
  have low := f.low
  simp only [Point108,nextMult,zeroMult,v0] at low
  have dx := predMult x (show 0<k-1 by omega)
  by_cases ar : R+1≤s
  · have ra := S.diffMult f.ha.1 ar
    rw [nextMult] at ra
    have := S.shortSingle f.xcrit (show k-1-1<k+1 by omega) c f.hk
      (S.via (S.add (S.mult_mem f.hi.1 i) ra) (by omega))
    omega
  have := S.atomOnly f.hk a f.ha (S.via (S.add (S.diffMult f.hi.1
    (show i≤k-1-1 by omega)) (S.diffMult f.ha.1 (show s≤R by omega))) (by omega))
  omega

end P20.NS
