module

public import P20.Rectangle.Replacement.Square109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h : Nat}

theorem narrowGap109 (f : S.Frame a b x y c) (hp : S.P p) (sum : p+p=S.F)
    (ux : S.Uses (p+b) x) (uy : S.Uses (p+y) x)
    (inc : S.mem (p+x-mult a n)) (gap : S.Uses (mult a n) c)
    (single : S.Single (mult c h) c) : S.mem (mult a n-mult c (h+1)) := by
  have nd := f.nd
  simp at nd
  obtain ⟨A,C,e0⟩ := S.extractak_ f gap
    (fun t => S.opposite sum ux (S.usesMore t (S.via (S.add inc f.hk.1) (by omega))))
    (fun t => S.noLoop hp.1 x (S.usesMore t (S.via (S.add inc f.hk.1) (by omega))))
    (fun t => S.opposite sum uy (S.usesMore t (S.via (S.add inc f.hk.1) (by omega))))
  simp only [word5,zeroMult] at e0
  have lt : A<n := by
    apply Nat.lt_of_not_ge
    intro ge
    have := S.pos (S.diffMult f.ha.1 ge)
    have := f.hk.2.1
    have := S.pos (S.mult_mem f.hk.1 C)
    omega
  have gt : h≤C := by
    apply Nat.le_of_not_gt
    intro g
    have d0 := S.usesDiff f.ha lt
    unfold Uses at d0
    have dc := S.diffMult f.hk.1 (show C+1≤h by omega)
    rw [nextMult] at dc
    have := single _ f.ha (S.via (S.add d0 dc) (by omega))
    omega
  rw [nextMult]
  exact S.via (S.add (S.mult_mem f.ha.1 A) (S.diffMult f.hk.1 gt)) (by omega)

theorem edgeGap109 (f : S.Mix109 a b x y c 2 2 u v) (hp : S.P p)
    (sum : p+p=S.F) (no : ¬S.P (y-c))
    (e : S.Edge109 x y a b c p 2 2 u v) (single : S.Single (mult c (v+2)) c) : False := by
  obtain ⟨_,py,pc,pb,_⟩ := e
  have sw := f.swap
  simp only [show (2:Nat)=1+1 by decide,nextMult x,zeroMult] at py
  have e0 : p+b=x+mult c (v+2) := by simpa using pb
  have up : 0<u := by
    by_cases g : u=0
    · rw [g,zeroMult] at pc
      exact (no (by rw [show y-c=p by omega];exact hp)).elim
    omega
  have g := f.yb.1.2 _ (S.mult_mem f.ha.1 u) (posMult f.ha.2.1 up)
  rw [show (2:Nat)=1+1 by decide,nextMult y,nextMult y,zeroMult] at g
  rw [nextMult a,nextMult c] at sw
  rw [nextMult c,nextMult c] at e0
  have d0 := S.narrowGap109 (n:=u+u+1) f.toFrame hp sum
    (S.via (S.mult_mem f.hk.1 (v+2)) (by rw [nextMult,nextMult];omega))
    (S.via f.hi.1 (by omega))
    (by rw [nextMult,mult_split];exact S.via (S.mult_mem f.hk.1 v) (by omega))
    (by unfold Uses;rw [nextMult,mult_split];exact S.via g (by omega)) single
  simp only [nextMult,mult_split] at d0
  have cv := S.mult_mem f.hk.1 v
  have ua := S.mult_mem f.ha.1 u
  exact S.gap (S.via (S.add (S.add d0 cv) (S.add ua f.hx.1)) (by omega))
end P20.NS
