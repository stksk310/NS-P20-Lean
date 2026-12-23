module

public import P20.Rectangle.Replacement.LastB109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h : Nat}

theorem lastA109 (f : S.Mix109 a b x y c 2 2 u v) (hp : S.P p) (sum : p+p=S.F)
    (t : S.Strip109 x y a (p+b) 2 2 0 0 (u+1+(u+1)))
    (s : S.Strip109 x y c (p+a) 2 2 0 0 (v+1+(v+1)))
    (r : S.Strip109 x y b (p+c) 2 2 1 0 h) : False := by
  have pb : p+b=mult a (u+1+(u+1)) := by simpa [xyz109] using t.eq
  have pa : p+a=mult c (v+1+(v+1)) := by simpa [xyz109] using s.eq
  have pc : p+c=x+mult b h := by simpa [xyz109] using r.eq
  have nc := S.opposite sum (S.stripX109 f.hi f.hx r (by decide))
  rcases S.reduceX109 (S.flipAxis108 f.toRect108) (hp.1.2 _ f.hi.1 f.hi.2.1)
    (S.noLoop hp.1 _) nc with px|⟨A,B,L,g,lt⟩
  · exact S.lastB109 f hp sum pb pa pc r.pos t.pure s.pure px
  unfold xyz109 at g
  have first : S.F+b=x+y+mult a u+mult c (v+1) := by simpa using S.firstWord109 f
  apply S.blockY109 (n:=A) (d:=B) (e:=0) f.toFrame f.xcrit (by omega) lt pc pb f.swap
  · rw [show u+1+(u+1)+0-1=u+u+1 by omega]
    rw [show u+1+(u+1)=u+u+1+1 by omega,nextMult a] at pb
    rw [mult_split c,nextMult c] at pa
    exact S.via (S.add (S.mult_mem f.hk.1 v) (S.mult_mem f.hk.1 (v+1))) (by rw [nextMult];omega)
  rw [Nat.add_zero]
  rw [nextMult c] at first
  exact S.via (S.add f.hi.1 (S.mult_mem f.hk.1 v)) (by omega)

theorem lastC109 (f : S.Mix109 a b x y c 2 2 u v) (hp : S.P p) (sum : p+p=S.F)
    (no : ¬S.P (a-c))
    (t : S.Strip109 x y c (p+b) 2 2 0 0 (v+1+(v+1)+1))
    (s : S.Strip109 x y a (p+c) 2 2 0 0 (u+1+(u+1)-1))
    (r : S.Strip109 x y b (p+a) 2 2 1 0 h) : False := by
  have pb : p+b=mult c (v+1+(v+1)+1) := by simpa [xyz109] using t.eq
  have pc : p+c=mult a (u+1+(u+1)-1) := by simpa [xyz109] using s.eq
  have pa : p+a=x+mult b h := by simpa [xyz109] using r.eq
  have pos : 0<u := by
    by_cases u0 : u=0
    · subst u
      have := (show p+c=a by simpa using pc)
      exact (no (by rw [show a-c=p by omega];exact hp)).elim
    omega
  have use := S.stripX109 f.hi f.hx r (by decide)
  obtain ⟨D,J,G,g⟩ := S.extractxjk_ f.toFrame (hp.1.2 _ f.hi.1 f.hi.2.1)
    (S.opposite sum use) (S.noLoop hp.1 _)
  simp only [word5,zeroMult] at g
  have lt : J<2 := by
    apply Nat.lt_of_not_ge
    intro ge
    have m := S.add (S.add (S.mult_mem f.hx.1 D) (S.diffMult f.hj.1 ge)) (S.mult_mem f.hk.1 G)
    have := S.pos m
    have := S.offB109 f.toRect108 sum (.inl use)
    exact S.opposite sum use (S.via (f.ya.1.2 _ m (by omega)) (by omega))
  have first : S.F+b=x+y+mult a u+mult c (v+1) := by simpa using S.firstWord109 f
  apply S.blockY109 (n:=G) (d:=D) (e:=1) (S.turn109 f.toFrame) f.xcrit
    (by omega) lt pa pb (f.swap.trans (Int.add_comm _ _))
  · rw [Nat.add_sub_cancel]
    rw [nextMult c] at pb
    rw [show u+1+(u+1)-1=u+u+1 by omega,nextMult a] at pc
    exact S.via (S.mult_mem f.ha.1 (u+u)) (by omega)
  have da := S.usesDiff f.ha pos
  simp only [Uses,zeroMult] at da
  exact S.via (S.add f.hi.1 da) (by omega)
end P20.NS
