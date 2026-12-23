module

public import P20.Rectangle.Stairs.Distance110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

theorem thin110 (hx : S.Atom x) (hy : S.Atom y) (hb : S.Atom b) 
    (use : S.Uses (x+y) w) (sum : p+q=S.F)
    (s : p+w=mult x i+mult b h) (t : q+w=mult y j+mult b d) :
    (i≤1 ∨ j≤1) ∧ (0<i → 0<j → ¬ S.mem (x+y-w-w)) := by
  unfold Uses at use
  have rest := S.add (S.mult_mem hb.1 h) (S.mult_mem hb.1 d)
  constructor
  · by_cases g : i≤1 ∨ j≤1
    · exact g
    have dx := S.diffMult hx.1 (show 1+1≤i by omega)
    have dy := S.diffMult hy.1 (show 1+1≤j by omega)
    simp only [nextMult,zeroMult] at dx dy
    exact (S.gap (S.via (S.add (S.add (S.add dx dy) rest) (S.add use use)) (by omega))).elim
  intro ix jy m0
  have dx := S.usesDiff hx ix
  have dy := S.usesDiff hy jy
  simp only [Uses,zeroMult] at dx dy
  exact S.gap (S.via (S.add (S.add (S.add dx dy) rest) m0) (by omega))

def Profile110 (x a b c w p : Int) (k m v δ : Nat) :=
  ∃ h n, S.F+a=mult x (k-1)+mult b h+mult c n ∧
    p+w=mult x (m-1)+mult b (h+δ) ∧ n+1=m*(v+1)+2*δ

theorem profileA110 (f : S.Mix109 a b x y c k l u v) (sum : p+q=S.F)
    (t : S.Lane109 x y b (p+c) k l)
    (r : S.Strip109 x y c (q+a) k l i 0 (m*(v+1)))
    (pos : 0<i) (eq : i+m=k) : S.Profile110 x a b c c p k m v 0 := by
  obtain ⟨I,J,H,t⟩ := t
  have tip := S.tipA109 f sum t r
  unfold TipAxis109 at tip
  have g := t.eq
  have e0 := r.eq
  have n0 := r.pos
  have d0 := predMult c n0
  have ji : J=0 := by omega
  subst J
  simp only [xyz109,zeroMult,Int.add_zero] at g e0
  refine ⟨H,m*(v+1)-1,?_,?_,by omega⟩
  · rw [show k-1=I+i by omega,mult_split x]
    omega
  rw [show m-1=I by omega,Nat.add_zero]
  exact g

theorem profileC110 (f : S.Mix109 a b x y c k l u v) (sum : p+q=S.F)
    (t : S.Lane109 x y b (p+a) k l)
    (r : S.Strip109 x y c (q+b) k l i 0 (m*(v+1)+1))
    (pos : 0<i) (eq : i+m=k) : S.Profile110 x a b c a p k m v 1 := by
  obtain ⟨I,J,H,t⟩ := t
  have tip := S.tipC109 f sum t r
  unfold TipAxis109 at tip
  have g := t.eq
  have e0 := r.eq
  have n0 := t.pos
  have d0 := predMult b n0
  have ji : J=0 := by omega
  subst J
  simp only [xyz109,zeroMult,Int.add_zero] at g e0
  refine ⟨H-1,m*(v+1)+1,?_,?_,by omega⟩
  · rw [show k-1=I+i by omega,mult_split x]
    omega
  rw [show m-1=I by omega,show H-1+1=H by omega]
  exact g
end P20.NS
