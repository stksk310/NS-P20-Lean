module

public import P20.Rectangle.Flat.Full113

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

set_option maxHeartbeats 600000 in
theorem width113 (B : S.Block113 a b x y c p q k l d m R V T W r v t w i j h I J s) (md : m<d) : i+1<m := by
  have f := B.f
  have := B.sum
  have := B.color
  have := B.dm
  have := B.g.tall
  have := B.ik
  have := B.jl
  obtain ⟨hv,hj,_,_⟩ := S.right113 B md
  obtain ⟨u,z,eq,zv,iu⟩ := S.rightWord113 B md
  obtain ⟨i2,j2,h2,I2,J2,s2,A⟩ := S.block113 (S.flip113 B.toLevel113)
  have fi := S.full113 A md
  have qa := A.pa
  have dy := predMult y (S.right113 A md).2.1
  have wa : S.F+a=word5 b a x y c 0 0 (i2+u) (j2-1) (h2+z) := by
    simp only [word5,zeroMult,mult_split];omega
  have fr := S.flipRow108 f.toRect108
  obtain ⟨_,_,_,pt⟩ := (S.gateWords108 fr).mp wa
  have lim := S.touch110 fr pt (by omega) (by omega)
  by_cases bad : i+1=m
  · have qb := S.first113 B hv
    rw [show k-i-d=0 by omega,zeroMult] at qb
    have dy' := predMult y (show 0<l-j-1 by omega)
    have wb : S.F+b=word5 a b x y c (r+1) 0 u (l-j-1-1) z := by
      simp only [word5,zeroMult];omega
    obtain ⟨_,_,_,pt'⟩ := (S.gateWords108 f.toRect108).mp wb
    have cap := S.cut112 f B.top (by omega) (by omega) pt' (by omega) (by omega)
    obtain ⟨hi,hj',ok⟩ := S.touch110 f.toRect108 pt' (by omega) (by omega)
    have pure := S.belowSingle (S.diffMult f.hk.1 (show z≤h by omega)) B.pure
    rcases (S.flatIff108 f B.fl hi hj').mp ok with hd|hl
    · have := S.bound112 f pt' pure B.high (by omega) (by omega) cap hd hj'
      omega
    have bd := S.bound112 f pt' pure f.low (by omega) (by omega) cap hi hl
    have low := f.low
    rw [show z=V by omega,show l-(l-j-1-1)=l by omega] at pt'
    have ux := S.usesDiff f.hi (show 1<k-u by omega)
    simp only [Point108,Uses,nextMult,zeroMult] at low pt' ux
    have da := S.diffMult f.ha.1 cap
    rw [nextMult] at da
    have := S.pureLow112 f x f.hi (S.via (S.add (S.add ux
      da) (S.mult_mem f.ha.1 R)) (by omega))
    have nd := f.nd
    simp at nd
    omega
  omega

end P20.NS
