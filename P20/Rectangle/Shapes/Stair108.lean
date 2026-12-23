module

public import P20.Rectangle.Shapes.Orient108

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c : Int} {k l i j d e r v R V I J m n s w : Nat}

structure Stair108 (a b x y c : Int) (k l d e R V : Nat) : Prop
    extends S.Rect108 a b x y c k l where
  dx : S.End108 a x y d
  ey : S.End108 a y x e
  wide : 1<d
  tall : 1<e
  low : Point108 a x y 1 e R V c
  other : ∃ n s w m f z, 1<n ∧ n≤l ∧ 1<m ∧ m≤k ∧ Point108 b x y 1 n s w c ∧ Point108 b x y m 1 f z c ∧ V<w ∧ z<w

theorem stairOrder108 (t : S.Stair108 a b x y c k l d e R V)
    (u : Point108 a x y i j r v c) (h : i≤k) (p : 1<i) (q : j<e) :
    r<R ∧ V<v := by
  obtain ⟨n,s,w,_,_,_,_,g,_,_,z,_,o,_⟩ := t.other
  have b := (S.endRange108 (S.flipAxis108 t.toRect108) t.ey).2
  rcases S.pointOrder108 t.toRect108 u t.low h b p q with f|f
  · exact f
  have := S.pointPressure108 (S.flipAxis108 t.toRect108) (pointRev108 t.low)
    (pointRev108 u) (pointRev108 z) g q f.1 (by omega)
  omega

theorem stairNoSwap108 (t : S.Stair108 a b x y c k l d e R V)
    (p : 0<m) (h : m≤R) (eq : mult a m=mult c n) : False := by
  have pn : 0<n := by
    have z := posMult t.ha.2.1 p
    by_cases b : n=0
    · rw [b,zeroMult] at eq;omega
    omega
  obtain ⟨r,v,u⟩ := S.endWord108 t.toRect108 t.dx
  obtain ⟨v0,f⟩ := least (fun z => ∃ i, Point108 a x y d 1 i z c) v ⟨r,u⟩
  obtain ⟨r0,g⟩ := f.1
  have b := (S.endRange108 t.toRect108 t.dx).2
  obtain ⟨N,s,w,M,F,Z,hn,q,hm,le,z,other,o,zw⟩ := t.other
  have low' : Point108 a x y 1 e (R-m) (V+n) c := by
    have l0 := t.low
    unfold Point108 at *
    have a1 := mult_split a (R-m) m
    rw [Nat.sub_add_cancel h] at a1
    rw [nextMult a] at l0
    rw [nextMult a,mult_split c]
    omega
  have ge : n≤v0 := by
    have e0 := (S.endRange108 (S.flipAxis108 t.toRect108) t.ey).2
    have := S.orient108 t.toRect108 g low' other z b e0 t.wide t.tall le q hm hn
    omega
  apply f.2 (v0-n) (by omega)
  refine ⟨r0+m,?_⟩
  unfold Point108 at g ⊢
  have e1 := mult_split c (v0-n) n
  rw [Nat.sub_add_cancel ge] at e1
  rw [nextMult a] at g
  rw [nextMult a,mult_split a r0 m]
  omega

theorem stairInject108 (t : S.Stair108 a b x y c k l d e R V)
    (u : Point108 a x y i j r v c) (z : Point108 a x y i j s w c)
    (h : r≤R) : s≤r → s=r ∧ w=v := by
  intro le
  unfold Point108 at u z
  rw [nextMult] at u z
  by_cases p : s<r
  · have a0 := strictMult t.ha.2.1 p
    have vc : v≤w := by
      apply Nat.le_of_not_lt
      intro d0
      have := strictMult t.hk.2.1 d0
      omega
    have a1 := mult_split a (r-s) s
    have b1 := mult_split c (w-v) v
    rw [Nat.sub_add_cancel le] at a1
    rw [Nat.sub_add_cancel vc] at b1
    exact (S.stairNoSwap108 t (m:=r-s) (n:=w-v) (by omega) (by omega) (by omega)).elim
  have h0 : s=r := by omega
  subst s
  by_cases b : v<w
  · have := strictMult t.hk.2.1 b;omega
  by_cases b' : w<v
  · have := strictMult t.hk.2.1 b';omega
  omega

theorem stairUnique108 (t : S.Stair108 a b x y c k l d e R V)
    (u : Point108 a x y i j r v c) (z : Point108 a x y i j s w c)
    (h : i≤k) (p : 1<i) (q : j<e) : s=r ∧ w=v := by
  have := S.stairOrder108 t u h p q
  have := S.stairOrder108 t z h p q
  by_cases b : s≤r
  · exact S.stairInject108 t u z (by omega) b
  have := S.stairInject108 t z u (by omega) (by omega)
  omega
end P20.NS
