module

public import P20.Rectangle.Replacement.Line109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c p q z : Int} {k l u v i j n I J N : Nat}

theorem laneUse109 (h : S.Lane109 x y z p k l) (hx : S.Atom x) (hy : S.Atom y)
    (hz : S.Atom z) : S.Uses p z := by
  obtain ⟨i,j,n,t⟩ := h
  have e := t.eq
  unfold xyz109 at e
  have w := S.usesDiff hz t.pos
  simp only [Uses,zeroMult] at w
  unfold Uses
  exact S.via (S.add (S.add (S.mult_mem hx.1 i) (S.mult_mem hy.1 j)) w) (by omega)

theorem splitAxes109 (f : S.Mix109 a b x y c k l u v)
    (h : S.Lane109 x y a p k l) (g : S.Lane109 x y c q k l)
    (d : p+q=S.F+b+c) :
    ∃ i j I J m, 0<m ∧ i+I+m=k ∧ j+J+m=l ∧
      S.Strip109 x y a p k l i j (m*(u+1)-1) ∧
      S.Strip109 x y c q k l I J (m*(v+1)+1) := by
  obtain ⟨i,j,n,t⟩ := h
  obtain ⟨I,J,N,r⟩ := g
  have s := t.eq
  have w := r.eq
  unfold xyz109 at s w
  have z := predMult c r.pos
  have cr := S.belowSingle (S.diffMult f.hk.1 (show N-1≤N by omega)) r.pure
  obtain ⟨m,pos,h1,h2,h3,h4⟩ := S.line109 f (i:=i+I) (j:=j+J)
    (by rw [mult_split x,mult_split y];omega) t.pure cr
  have := r.pos
  exact ⟨i,j,I,J,m,pos,h1,h2,by rw [← h3,Nat.add_sub_cancel];exact t,
    by rw [← h4,show N-1+1=N by omega];exact r⟩

theorem splitAxesA109 (f : S.Mix109 a b x y c k l u v)
    (h : S.Lane109 x y a p k l) (g : S.Lane109 x y c q k l)
    (d : p+q=S.F+b+a) :
    ∃ i j I J m, 0<m ∧ i+I+m=k ∧ j+J+m=l ∧
      S.Strip109 x y a p k l i j (m*(u+1)) ∧
      S.Strip109 x y c q k l I J (m*(v+1)) := by
  obtain ⟨i,j,n,t⟩ := h
  obtain ⟨I,J,N,r⟩ := g
  have s := t.eq
  have w := r.eq
  unfold xyz109 at s w
  have z := predMult a t.pos
  have cr := S.belowSingle (S.diffMult f.ha.1 (show n-1≤n by omega)) t.pure
  obtain ⟨m,pos,h1,h2,h3,h4⟩ := S.line109 f (i:=i+I) (j:=j+J)
    (by rw [mult_split x,mult_split y];omega) cr r.pure
  have := t.pos
  exact ⟨i,j,I,J,m,pos,h1,h2,by rw [← h3,show n-1+1=n by omega];exact t,
    by rw [← h4];exact r⟩

def JoinA109 (x y a b c p q : Int) (k l u v : Nat) :=
  ∃ i j I J m, 0<m ∧ i+I+m=k ∧ j+J+m=l ∧
    S.Strip109 x y a (p+b) k l i j (m*(u+1)) ∧
    S.Strip109 x y c (q+a) k l I J (m*(v+1)) ∧ S.Lane109 x y b (p+c) k l
def JoinC109 (x y a b c p q : Int) (k l u v : Nat) :=
  ∃ i j I J m, 0<m ∧ i+I+m=k ∧ j+J+m=l ∧
    S.Strip109 x y a (q+c) k l i j (m*(u+1)-1) ∧
    S.Strip109 x y c (p+b) k l I J (m*(v+1)+1) ∧ S.Lane109 x y b (p+a) k l

theorem joined109 (f : S.Mix109 a b x y c k l u v)
    (hp : S.Outer108 a b x y k l p) (hq : S.Outer108 a b x y k l q)
    (e : p+q=S.F) :
    (S.JoinA109 x y a b c p q k l u v ∧ S.JoinA109 x y a b c q p k l u v) ∨
    (S.JoinC109 x y a b c p q k l u v ∧ S.JoinC109 x y a b c q p k l u v) := by
  have bad (p) (l0 : S.Lane109 x y b (p+a) k l) (no : ¬S.Uses (p+a) b) :=
    no (S.laneUse109 l0 f.hi f.hj f.hx)
  have bad' (p) (l0 : S.Lane109 x y c (p+a) k l) (no : ¬S.Uses (p+a) c) :=
    no (S.laneUse109 l0 f.hi f.hj f.hk)
  rcases S.mixedCycle109 f hp hq e with ⟨r,s⟩|⟨r,s⟩
  · obtain ⟨p1,p2,p3⟩ := (S.mixLane109 f hp.1 (.inl r)).resolve_right
      (fun t => bad' p t.1 r.2.1)
    obtain ⟨q1,q2,q3⟩ := (S.mixLane109 f hq.1 (.inl s)).resolve_right
      (fun t => bad' q t.1 s.2.1)
    obtain ⟨_,_,_,_,_,d,h,j,z,w⟩ := S.splitAxes109 f q3 p2 (by omega)
    obtain ⟨_,_,_,_,_,D,H,J,Z,W⟩ := S.splitAxes109 f p3 q2 (by omega)
    exact .inr ⟨⟨_,_,_,_,_,d,h,j,z,w,p1⟩,_,_,_,_,_,D,H,J,Z,W,q1⟩
  obtain ⟨p1,p2,p3⟩ := (S.mixLane109 f hp.1 (.inr r)).resolve_left
    (fun t => bad p t.1 r.2.2.2.1)
  obtain ⟨q1,q2,q3⟩ := (S.mixLane109 f hq.1 (.inr s)).resolve_left
    (fun t => bad q t.1 s.2.2.2.1)
  obtain ⟨_,_,_,_,_,d,h,j,z,w⟩ := S.splitAxesA109 f p2 q1 (by omega)
  obtain ⟨_,_,_,_,_,D,H,J,Z,W⟩ := S.splitAxesA109 f q2 p1 (by omega)
  exact .inl ⟨⟨_,_,_,_,_,d,h,j,z,w,p3⟩,_,_,_,_,_,D,H,J,Z,W,q3⟩
end P20.NS
