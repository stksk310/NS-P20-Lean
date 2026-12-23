module

public import P20.Rectangle.Flat.Right113

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem full113 (B : S.Block113 a b x y c p q k l d m R V T W r v t w i j h I J s) (md : m<d) : i+1=m := by
  have f := B.f
  have := B.sum
  have := B.color
  have := B.dm
  have := B.ik
  have := B.jl
  obtain ⟨hv,hj,_,_⟩ := S.right113 B md
  obtain ⟨_,_,_,_,_,_,A⟩ := S.block113 (S.flip113 B.toLevel113)
  obtain ⟨u,z,qy,_,iu⟩ := S.rightWord113 A md
  have ux := S.usesDiff f.hi (show 0<u by omega)
  simp only [Uses,zeroMult] at ux
  have yx : S.Uses (q+y) x := S.via (S.add ux (S.mult_mem f.hk.1 z)) (by omega)
  by_cases lt : i+1<m
  · have qb := S.first113 B hv
    have dx := S.usesDiff f.hi (show 0<k-i-d by omega)
    simp only [Uses,zeroMult] at dx
    have bx : S.Uses (q+b) x := S.via (S.add (S.add dx (S.mult_mem f.hj.1 (l-j-1)))
      (S.mult_mem f.ha.1 (r+1))) (by omega)
    obtain ⟨U,Z,px⟩ := S.extractak_ f.toFrame (B.hp.1.1.2 _ f.hi.1 f.hi.2.1)
      (S.rev111 A.sum bx) (S.noLoop B.hp.1.1 _) (S.rev111 A.sum yx)
    simp [word5] at px
    have wd : S.F+b=word5 a b x y c (r+1+U) 0 (k-i-d-1) (l-j-1) Z := by
      have := predMult x (show 0<k-i-d by omega)
      simp only [word5,mult_split a (r+1),zeroMult];omega
    obtain ⟨_,_,_,pt⟩ := (S.gateWords108 f.toRect108).mp wd
    have cap := S.cut112 f B.top (by omega) (by omega) pt (by omega) (by omega)
    have pa := B.pa
    by_cases le : h≤Z
    · have ok : S.Touch108 a x y (i+1) j := by
        unfold Touch108
        rw [nextMult]
        exact S.via (S.add (S.mult_mem f.ha.1 U) (S.diffMult f.hk.1 le)) (by omega)
      have := (S.flatIff108 f B.fl (by omega) hj).mp ok
      omega
    have da := S.diffMult f.ha.1 (show U+1≤R by omega)
    rw [nextMult] at da
    have nd := f.nd
    simp at nd
    have := S.pureLow112 f x f.hi (S.via (S.add (S.add da (S.mult_mem f.hi.1 i))
      (S.add (S.mult_mem f.hj.1 j) (S.diffMult f.hk.1 (show Z≤h by omega)))) (by omega))
    omega
  omega

end P20.NS
