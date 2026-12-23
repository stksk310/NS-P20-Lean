module

public import P20.Rectangle.Shapes.Ends108

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c : Int} {k l i j r v I J R V m n s w : Nat}

theorem pointRev108 (u : Point108 a x y i j r v c) : Point108 a y x j i r v c :=
  (Int.add_comm _ _).trans u

theorem pointOpp108 (t : S.Rect108 a b x y c k l)
    (u : Point108 a x y i j r v c) (z : Point108 a x y I J R V c)
    (h : i≤k) (q : j<J) : r<R ∨ v<V := by
  by_cases d : r<R
  · exact .inl d
  by_cases e : v<V
  · exact .inr e
  have a1 := S.diffMult t.ha.1 (show R+1≤r+1 by omega)
  have c1 := S.diffMult t.hk.1 (show V≤v by omega)
  have x1 := S.mult_mem t.hi.1 I
  have y1 := S.usesDiff t.hj q
  unfold Point108 at u z
  unfold Uses at y1
  have xy := S.shortSingle t.xcrit (show i<k+1 by omega) _ t.hj
    (S.via (S.add (S.add a1 c1) (S.add x1 y1)) (by omega))
  have nd := t.nd
  simp at nd
  omega

theorem pointOrder108 (t : S.Rect108 a b x y c k l)
    (u : Point108 a x y i j r v c) (z : Point108 a x y I J R V c)
    (h : i≤k) (g : J≤l) (p : I<i) (q : j<J) :
    (r<R ∧ V<v) ∨ (R<r ∧ v<V) := by
  have := S.pointOpp108 t u z h q
  have := S.pointOpp108 (S.flipAxis108 t) (pointRev108 z) (pointRev108 u) g p
  omega

theorem pointPressure108 (t : S.Rect108 a b x y c k l)
    (u : Point108 a x y i j r v c) (z : Point108 a x y I J R V c)
    (b0 : Point108 b x y m n s w c)
    (h : m≤k) (p : I<i) (d : r<R)
    (room : n+J≤j+l) : V+w<v := by
  apply Nat.lt_of_not_ge
  intro e
  have x1 := S.diffMult t.hi.1 h
  have x2 := S.diffMult t.hi.1 (Nat.le_of_lt p)
  have a1 := S.usesDiff t.ha (show r+1<R+1 by omega)
  have b1 := S.mult_mem t.hx.1 s
  have c1 := S.diffMult t.hk.1 e
  have y1 := S.diffMult t.hj.1 room
  rw [mult_split] at c1
  rw [mult_split,mult_split] at y1
  unfold Point108 at u z b0
  rw [nextMult] at b0
  unfold Uses at a1
  have := t.eq
  exact S.gap (S.via (S.add (S.add x1 x2) (S.add (S.add a1 b1) (S.add c1 y1))) (by omega))

theorem endOrder108 (t : S.Rect108 a b x y c k l)
    (u : Point108 a x y i 1 r v c) (z : Point108 a x y 1 J R V c)
    (b0 : Point108 b x y m 1 s w c)
    (h : i≤k) (g : J≤l) (p : 1<i) (q : 1<J) (f : m≤k)
    (o : V≤v) : r<R ∧ V+w<v := by
  have d := S.pointOrder108 t u z h g p q
  exact ⟨by omega,S.pointPressure108 t u z b0 f p
    (by omega) (by omega)⟩

theorem orient108 (t : S.Rect108 a b x y c k l)
    (u : Point108 a x y i 1 r v c) (z : Point108 a x y 1 J R V c)
    (b0 : Point108 b x y m 1 s w c) (b1 : Point108 b x y 1 n I j c)
    (h : i≤k) (g : J≤l) (p : 1<i) (q : 1<J)
    (f : m≤k) (e : n≤l) (a0 : 1<m) (a1 : 1<n) :
    (r<R ∧ I<s ∧ V+w<v ∧ V+w<j) ∨ (R<r ∧ s<I ∧ v+j<V ∧ v+j<w) := by
  have d := S.endOrder108 t u z b0 h g p q f
  have d' := S.endOrder108 (S.flipRow108 t) b0 b1 u f e a0 a1 h
  have l1 := S.endOrder108 (S.flipAxis108 t) (pointRev108 z) (pointRev108 u)
    (pointRev108 b1) g h q p e
  have l2 := S.endOrder108 (S.flipAxis108 (S.flipRow108 t)) (pointRev108 b1)
    (pointRev108 b0) (pointRev108 z) e f a1 a0 g
  omega
end P20.NS
