module

public import P20.Rectangle.Complement.Unit112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem even112 (E : S.Two112 a b x y c p q k l e R T W r 1)
    (qc : q+c=mult b s+mult y 2)
    (sk : s+1<k) (sl : s+1+(s+1)+2=l) : False := by
  have f := E.f
  have nd := f.nd
  simp at nd
  have top := E.top
  simp only [Point108,nextMult,zeroMult] at top qc
  have qx : q+x=mult b (s+1) := by rw [nextMult];omega
  have cap : T≤s+1 := by
    by_cases gt : s+1<T
    · have u0 := S.diffMult f.hx.1 (show s+1+1≤T by omega)
      rw [nextMult b (s+1)] at u0
      have := S.pureLow112 E.g x f.hi (S.via
        (S.add u0 (E.hq.1.1.2 _ f.hx.1 f.hx.2.1)) (by omega))
      omega
    omega
  have eq := copies112 E.top (T+1)
  have low := E.g.low
  have := E.ww
  rw [show W=0 by omega] at low
  simp only [Point108,zeroMult,Int.add_zero] at low
  have dx := S.diffMult f.hi.1 (show T+1≤k by omega)
  have dy := S.diffMult f.hj.1 (show T+1+(T+1)≤l by omega)
  rw [nextMult c] at eq
  have := S.shortSingle f.ycrit (show l<l+1 by omega) c f.hk
    (S.via (S.add (S.add (S.add dx dy) f.hj.1) (S.mult_mem f.hk.1 T)) (by
      rw [show mult y 1=y by simp] at low;omega))
  omega

theorem odd112 (E : S.Two112 a b x y c p q k l e R T W r 1)
    (eq : p+a=mult x i+mult c (s+1+1))
    (sk : s+1+1<k) (sl : s+1+(s+1)+3≤l) (sp : 0<s)
    (ix : i+s+1=k) : False := by
  have f := E.f
  have := f.tall
  have pc := E.pc
  rw [show min e 2-1=1 by omega,nextMult,zeroMult,Int.zero_add] at pc
  have dx := mult_split x i s
  rw [show i+s=k-1 by omega] at dx
  have sy := copies112 E.top s
  rw [nextMult c,nextMult c] at eq
  have link : mult b s+a=mult y (s+s-1)+mult c 3 := by
    have := predMult y (show 0<s+s by omega)
    simp only [nextMult,zeroMult]
    omega
  have ext := copies112 E.top 3
  have eq0 := f.eq
  have y0 := S.diffMult f.hj.1 (show s+s-1+(3+3)≤l by omega)
  rw [mult_split] at y0
  have b0 := S.usesDiff f.hx (show 0<3 by omega)
  simp only [Uses,zeroMult] at b0
  exact S.gap (S.via (S.add (S.add (S.diffMult f.hi.1 (show 3≤k by omega)) y0)
    (S.add b0 (S.mult_mem f.hx.1 s))) (by omega))

end P20.NS
