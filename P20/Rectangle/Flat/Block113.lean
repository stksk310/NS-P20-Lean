module

public import P20.Rectangle.Flat.JointY113

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

structure Block113 (a b x y c p q : Int) (k l d m R V T W r v t w i j h I J s : Nat) : Prop
    extends S.Level113 a b x y c p q k l d m R V T W r v t w where
  pa : p+a=mult x i+mult y j+mult c h
  pure : S.Single (mult c h) c
  vh : v≤h
  ik : i+d≤k
  jl : j+2≤l
  step : v<h → 2*d+i≤k
  pt : Point108 b x y I J s (h-1) c
  lim : I+i≤k ∧ J+j≤l
  hs : 0<s
  word : q+c=mult b s+mult x (k-i-I)+mult y (l-j-J)

theorem block113 (E : S.Level113 a b x y c p q k l d m R V T W r v t w) :
    ∃ i j h I J s, S.Block113 a b x y c p q k l d m R V T W r v t w i j h I J s := by
  have f := E.f
  have := E.sum
  obtain ⟨i,j,h,eq,hh,pure⟩ := S.cleanBlock112 f.toFrame E.hp.1.1 E.sp.1.1
    E.sp.1.2.1 E.sp.2.1
  obtain ⟨s,I,J,qc0,hs⟩ := S.extractxij_x f.toFrame E.qc E.sq.1.2.2.2 (S.noLoop E.hq.1.1 _)
  simp [word5] at qc0
  have wd : S.F+a=word5 b a x y c s 0 (I+i) (J+j) (h-1) := by
    have := predMult c hh
    simp only [word5,zeroMult,mult_split];omega
  obtain ⟨_,ik,jl,pt⟩ := (S.gateWords108 (S.flipRow108 f.toRect108)).mp wd
  have lim := S.commonHeight112 E.toDuo112 E.high E.top E.pc eq pure
  refine ⟨i,j,h,_,_,s,E,eq,pure,lim.1,lim.2.1,lim.2.2.1,fun u => (lim.2.2.2 u).1,
    pt,⟨by omega,by omega⟩,hs,?_⟩
  rwa [show k-i-(k-(I+i))=I by omega,show l-j-(l-(J+j))=J by omega]

theorem first113 (B : S.Block113 a b x y c p q k l d m R V T W r v t w i j h I J s) (hv : h=v) :
    q+b=mult x (k-i-d)+mult y (l-j-1)+mult a (r+1) := by
  have := B.ik
  have := B.jl
  have := B.sum
  have := B.f.eq
  have pa := B.pa
  rw [hv] at pa
  have high := B.high
  have dx := mult_split x (k-i-d) d
  have dy := predMult y (show 0<l-j by omega)
  rw [Nat.sub_add_cancel (by omega)] at dx
  have ax := mult_split x (k-i) i
  have ay := mult_split y (l-j) j
  rw [Nat.sub_add_cancel (by omega)] at ax ay
  simp only [Point108,nextMult,zeroMult] at high ⊢
  omega

end P20.NS
