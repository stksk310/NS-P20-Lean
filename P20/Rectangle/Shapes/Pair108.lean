module

public import P20.Rectangle.Shapes.Stair108

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c : Int} {k l d e m n R V T W i j r v s w : Nat}

def Stairs108 (a b x y c : Int) (k l : Nat) :=
  ∃ d e m n R V T W, S.Stair108 a b x y c k l d e R V ∧
    S.Stair108 b a y x c l k n m T W

theorem lowChange108 (t : S.Stair108 a b x y c k l d e R V)
    (z : Point108 a x y 1 e r v c) : S.Stair108 a b x y c k l d e r v := by
  obtain ⟨N,s,w,M,F,Z,hn,q,hm,le,h,y0,o,zw⟩ := t.other
  obtain ⟨r0,v0,g⟩ := S.endWord108 t.toRect108 t.dx
  have b := (S.endRange108 t.toRect108 t.dx).2
  have e0 := (S.endRange108 (S.flipAxis108 t.toRect108) t.ey).2
  have := S.orient108 t.toRect108 g z y0 h b e0 t.wide t.tall le q hm hn
  exact ⟨t.toRect108,t.dx,t.ey,t.wide,t.tall,z,N,s,w,M,F,Z,hn,q,hm,le,h,y0,by omega,zw⟩

theorem lowUnique108 (t : S.Stair108 a b x y c k l d e R V)
    (z : Point108 a x y 1 e r v c) : r=R ∧ v=V := by
  by_cases h : r≤R
  · exact S.stairInject108 t t.low z (by omega) h
  have := S.stairInject108 (S.lowChange108 t z) z t.low (by omega) (by omega)
  omega

theorem stairCompare108 (t : S.Stair108 a b x y c k l d e R V)
    (u : S.Stair108 b a y x c l k n m T W)
    (z : Point108 a x y i j r v c) (z' : Point108 b x y d' e' s w c)
    (h : i≤k) (p : 1<i) (q : j<e) (h' : e'≤l) (p' : 1<e') (q' : d'<m) :
    (e'+e≤j+l → V+w<v) ∧ (i+m≤d'+k → W+v<w) ∧
      (j+l<e'+e ∨ d'+k<i+m) := by
  have hm := (S.endRange108 (S.flipAxis108 u.toRect108) u.ey).2
  have he := (S.endRange108 (S.flipAxis108 t.toRect108) t.ey).2
  have b := S.pointPressure108 t.toRect108 z t.low z' (by omega) p
    (S.stairOrder108 t z h p q).1
  have f := S.pointPressure108 u.toRect108 (pointRev108 z') u.low (pointRev108 z) (by omega) p'
    (S.stairOrder108 u (pointRev108 z') h' p' q').1
  exact ⟨b,f,by omega⟩

theorem chooseStairs108 (t : S.Rect108 a b x y c k l)
    (na : ¬ S.Uses (x+y) a) (nb : ¬ S.Uses (x+y) b) :
    S.Stairs108 a b x y c k l ∨ S.Stairs108 b a x y c k l := by
  have t' := S.flipRow108 t
  have u := S.flipAxis108 t
  have u' := S.flipAxis108 t'
  obtain ⟨d,dx⟩ := S.endpoint108 t
  obtain ⟨e,ey⟩ := S.endpoint108 u
  obtain ⟨m,mx⟩ := S.endpoint108 t'
  obtain ⟨n,ny⟩ := S.endpoint108 u'
  have hd := S.endRange108 t dx
  have he := S.endRange108 u ey
  have hm := S.endRange108 t' mx
  have hn := S.endRange108 u' ny
  have dd : 1<d := by have := mt (S.endOne108 t dx).mp na;omega
  have mm : 1<m := by have := mt (S.endOne108 t' mx).mp nb;omega
  rw [Int.add_comm] at na nb
  have ee : 1<e := by have := mt (S.endOne108 u ey).mp na;omega
  have nn : 1<n := by have := mt (S.endOne108 u' ny).mp nb;omega
  obtain ⟨r,v,A⟩ := S.endWord108 t dx
  obtain ⟨R,V,B⟩ := S.endWord108 u ey
  obtain ⟨s,w,C⟩ := S.endWord108 t' mx
  obtain ⟨T,W,D⟩ := S.endWord108 u' ny
  rcases S.orient108 t A (pointRev108 B) C (pointRev108 D)
    hd.2 he.2 dd ee hm.2 hn.2 mm nn with h|h
  · exact .inl ⟨d,e,m,n,R,V,s,w,
      ⟨t,dx,ey,dd,ee,pointRev108 B,n,T,W,m,s,w,nn,hn.2,mm,hm.2,pointRev108 D,C,by omega,by omega⟩,
      ⟨u',ny,mx,nn,mm,pointRev108 C,d,r,v,e,R,V,dd,hd.2,ee,he.2,pointRev108 A,B,by omega,by omega⟩⟩
  exact .inr ⟨m,n,d,e,T,W,r,v,
    ⟨t',mx,ny,mm,nn,pointRev108 D,e,R,V,d,r,v,ee,he.2,dd,hd.2,pointRev108 B,A,by omega,by omega⟩,
    ⟨u,ey,dx,ee,dd,pointRev108 A,m,s,w,n,T,W,mm,hm.2,nn,hn.2,pointRev108 C,D,by omega,by omega⟩⟩
end P20.NS
