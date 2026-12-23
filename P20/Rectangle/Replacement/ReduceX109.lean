module

public import P20.Rectangle.Replacement.Interior109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h : Nat}

theorem dropX109 (f : S.Rect108 a b x y c k l)
    (ny : ¬S.Uses p y) (nc : ¬S.Uses p c)
    (hz : S.Atom z) (hw : S.Atom w) (ne : z≠w) (g : S.P (mult x k-w))
    (rest : S.mem (p-(mult x k+z))) :
    ∃ A B L, mult x k+z=xyz109 a b x A B L ∧ L<k := by
  have m := g.1.2 _ hz.1 hz.2.1
  have h0 := S.add rest hw.1
  have e : S.mem (p-(mult x k-w+z)) := S.via h0 (by omega)
  obtain ⟨A,B,L,r⟩ := S.extractaxi_ f.toFrame m
    (fun t => ny (S.usesMore t e)) (fun t => nc (S.usesMore t e))
  simp only [word5,zeroMult] at r
  have lt : L<k := by
    apply Nat.lt_of_not_ge
    intro ge
    have use : S.Uses z w := S.via (S.add
      (S.add (S.mult_mem f.ha.1 A) (S.mult_mem f.hx.1 B)) (S.diffMult f.hi.1 ge)) (by omega)
    exact ne (S.atomOnly hz _ hw use).symm
  rcases f.gen w hw with q0|q0|q0|q0|q0
  · have u0 := f.kl
    have t0 := S.usesDiff f.hi (show 0<k by omega)
    simp only [Uses,zeroMult] at t0
    exact (g.1.1 (by rw [q0];simpa using t0)).elim
  · exact ⟨A+1,B,L,by simp only [xyz109,nextMult];omega,lt⟩
  · exact ⟨A,B+1,L,by simp only [xyz109,nextMult];omega,lt⟩
  · exact (ny (S.via (S.add rest m) (by omega))).elim
  exact (nc (S.via (S.add rest m) (by omega))).elim

theorem reduceX109 (f : S.Rect108 a b x y c k l)
    (m : S.mem p) (ny : ¬S.Uses p y) (nc : ¬S.Uses p c) :
    p=mult x k ∨ ∃ A B L, p=xyz109 a b x A B L ∧ L<k := by
  obtain ⟨a0,b0,l0,r⟩ := S.extractaxi_ f.toFrame m ny nc
  simp only [word5,zeroMult] at r
  obtain ⟨L,⟨A,B,h⟩,mn⟩ := least (fun L => ∃ A B, p=xyz109 a b x A B L)
    l0 ⟨a0,b0,by unfold xyz109;omega⟩
  by_cases lt : L<k
  · exact .inr ⟨A,B,L,h,lt⟩
  unfold xyz109 at h
  have nd := f.nd
  simp at nd
  have ax := S.mult_mem f.ha.1 A
  have bx := S.mult_mem f.hx.1 B
  have dx := S.diffMult f.hi.1 (show k≤L by omega)
  by_cases gt : k<L
  · have r0 := S.usesDiff f.hi gt
    unfold Uses at r0
    obtain ⟨U,V,W,d0,g⟩ := S.dropX109 f ny nc f.hi f.ha (by omega) f.xa
      (S.via (S.add (S.add ax bx) r0) (by omega))
    have split := mult_split x (L-(k+1)) (k+1)
    rw [Nat.sub_add_cancel (by omega),nextMult] at split
    apply False.elim
    apply mn (W+(L-(k+1))) (by omega)
    exact ⟨A+U,B+V,by unfold xyz109 at *;rw [mult_split,mult_split,mult_split];omega⟩
  have lk : L=k := by omega
  subst L
  by_cases ha : 0<A
  · have t := S.usesDiff f.ha ha
    simp only [Uses,zeroMult] at t
    obtain ⟨U,V,W,d0,g⟩ := S.dropX109 f ny nc f.ha f.hx (by omega) f.xb
      (S.via (S.add t bx) (by omega))
    have := predMult a ha
    exact (mn W g ⟨A-1+U,B+V,by unfold xyz109 at *;rw [mult_split,mult_split];omega⟩).elim
  by_cases hb : 0<B
  · have t := S.usesDiff f.hx hb
    simp only [Uses,zeroMult] at t
    obtain ⟨U,V,W,d0,g⟩ := S.dropX109 f ny nc f.hx f.ha (by omega) f.xa
      (S.via (S.add t ax) (by omega))
    have := predMult b hb
    exact (mn W g ⟨A+U,B-1+V,by unfold xyz109 at *;rw [mult_split,mult_split];omega⟩).elim
  simp only [show A=0 by omega,show B=0 by omega,zeroMult,Int.zero_add] at h
  exact .inl h
end P20.NS
