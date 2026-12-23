module

public import P20.Rectangle.Stairs.Unsplit110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}
theorem rimA110 (f : S.Mix109 a b x y c k l u v) (sum : p+q=S.F)
    (t : S.Strip109 x y b (p+c) k l I 0 h)
    (r : S.Strip109 x y c (q+a) k l i 0 (m*(v+1)))
    (eq : i+m=k) : S.Profile110 x a b c c p k m v 0 := by
  have tip := S.tipA109 f sum t r
  unfold TipAxis109 at tip
  have := f.ll
  have g := t.eq
  have e0 := r.eq
  have n0 := r.pos
  have d0 := predMult c n0
  simp only [xyz109,zeroMult,Int.add_zero] at g e0
  refine ⟨h,m*(v+1)-1,?_,?_,by omega⟩
  · rw [show k-1=I+i by omega,mult_split x]
    omega
  rw [show m-1=I by omega,Nat.add_zero]
  exact g

theorem rimC110 (f : S.Mix109 a b x y c k l u v) (sum : p+q=S.F)
    (t : S.Strip109 x y b (p+a) k l I 0 h)
    (r : S.Strip109 x y c (q+b) k l i 0 (m*(v+1)+1))
    (eq : i+m=k) : S.Profile110 x a b c a p k m v 1 := by
  have tip := S.tipC109 f sum t r
  unfold TipAxis109 at tip
  have := f.ll
  have g := t.eq
  have e0 := r.eq
  have n0 := t.pos
  have d0 := predMult b n0
  simp only [xyz109,zeroMult,Int.add_zero] at g e0
  refine ⟨h-1,m*(v+1)+1,?_,?_,by omega⟩
  · rw [show k-1=I+i by omega,mult_split x]
    omega
  rw [show m-1=I by omega,show h-1+1=h by omega]
  exact g

theorem linkFlip110 (s : S.Link109 x y z w b p q k l u v d m) :
    S.Link109 y x z w b p q l k u v d m := by
  obtain ⟨i,j,I,J,h0,h1,h2,r,t,g⟩ := s
  exact ⟨j,i,J,I,h0,h2,h1,S.stripFlip109 r,S.stripFlip109 t,S.flipLane110 g⟩

theorem number110 (hm : 0<m) (lt : m<M) (r : Narrow110 m M n)
    (no : m=1 → 3≤M → False) : m=2 ∧ n=1 ∧ 4≤M := by
  unfold Narrow110 at r
  by_cases e : m=1
  · exact (no e (by omega)).elim
  omega
end P20.NS
