module

public import P20.Rectangle.Stairs.Slice110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}
variable {R V T W r s H t B D Z U : Nat}

theorem roof110 (f : S.Stair108 a b x y c k l d e R V)
    (g : S.Stair108 b a y x c l k l k T W)
    (flat : S.Flat108 a x y d e)
    (q0 : Point108 b x y 1 l t H c)
    (p1 : Point108 b x y i j s h c)
    (ix : i+d=k+1) (jy : j+e=l+1) (je : j<e) (ts : t<s)
    (hc : S.Single (mult c H) c) : ¬ S.mem (S.F+b-mult x i-mult c (V+1)) := by
  intro w
  obtain ⟨I,J,u,n,p0,lim,le,vn⟩ := S.slice110 f.toRect108 w
  have := f.tall
  have lt := S.pointPressure108 g.toRect108 (pointRev108 q0) (pointRev108 p1)
    (pointRev108 p0) le (by omega) ts (by omega)
  obtain ⟨hi,hj,ok⟩ := S.touch110 f.toRect108 p0 (by omega) le
  have := (S.flatIff108 f flat hi hj).mp ok
  have q := (S.peel110 f.toRect108 f.low p0 hi (by omega) vn
    (S.belowSingle (S.diffMult f.hk.1 (by omega)) hc)).2
  obtain ⟨h0,h1,t0⟩ := S.touch110 f.toRect108 q (by omega) (by omega)
  have := (S.flatIff108 f flat h0 h1).mp t0
  omega

theorem noDeep110 (asym : S.AS) (f : S.Stair108 a b x y c k l d e R V)
    (g : S.Stair108 b a y x c l k l k T W)
    (flat : S.Flat108 a x y d e)
    (cov : S.Cover108 b x y k l [(1,l),(k,1),(i,j)])
    (p1 : Point108 b x y i j s h c)
    (ix : i+d=k+1) (jy : j+e=l+1) (hi : 1<i) (hj : 1<j) (id : i<d) : False := by
  obtain ⟨r,v,p0,rr,_⟩ := S.stairHigh108 f
  obtain ⟨t,H,qr,_,_,hc⟩ := S.stairHigh108 g
  have q0 := pointRev108 qr
  have hd := (S.endRange108 f.toRect108 f.dx).2
  have := f.tall
  have := f.wide
  have vh := (S.stairCompare108 f g p0 p1 hd f.wide f.tall
    (by omega) hj (by omega)).1 (by omega)
  have st := S.stairOrder108 g (pointRev108 p1) (by omega) hj (by omega)
  have fr := S.flipRow108 f.toRect108
  have ts : t<s := by
    rcases S.pointOrder108 fr p1 q0 (by omega) (by omega) hi (by omega) with h0|h0
    · have := S.pointPressure108 fr p1 q0 p0 hd hi h0.1 (by omega)
      omega
    exact h0.1
  have hh := S.pointPressure108 g.toRect108 qr (pointRev108 p1)
    (pointRev108 p0) (by omega) (by omega) ts (by omega)
  have je := S.steep110 f g p0 p1 ix rr st.1 (by omega) hc
  have cut := S.reflectCut110 asym f.hi (S.roof110 f g flat q0 p1 ix jy je ts hc)
  obtain ⟨I,J,u,n,p2,cap,ik,jl,lo,lt⟩ := S.replaceCut110 f.toRect108 q0 cut
    (by omega) (by omega)
  have edge := S.axisCut110 f g p0 (by omega) q0 p2 ik jl (by omega) lt hc
  exact S.narrow110 fr cov p1 p2 edge.1 edge.2 (by omega)
    (S.belowSingle (S.diffMult f.hk.1 (by omega)) hc) hi hj cap

end P20.NS
