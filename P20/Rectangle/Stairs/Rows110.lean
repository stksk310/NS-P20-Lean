module

public import P20.Rectangle.Stairs.Twelve110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

def RowsA110 (x y c b m l H D : Int) :=
  (m+1)*x+3*y-(m+3)*c=b ∧ x+l*y-(m-1)*c=H*b ∧ (m+2)*c-2*y=D*b
def RowsC110 (x y c b m l H D : Int) :=
  -x-(m-1)*y+(m+3)*c=b ∧ x+l*y-3*c=H*b ∧ (m+1)*x+y-(m+1)*c=D*b

theorem axes110 (f : S.Frame z b x y w) (t : S.Pair110 x y z w b p q l M d)
    (sum : p+q=S.F) (uz : S.Uses (x+y) z) (uw : S.Uses (x+y) w) :
    (∃ i h, S.Strip109 x y b (p+w) (M+1) l i 0 h) ∧
    (∃ j n, S.Strip109 x y b (q+w) (M+1) l 0 j n) := by
  obtain ⟨i,j,h,g⟩ := t.pw
  obtain ⟨I,J,H,r⟩ := t.qw
  have e0 := S.third109 f.hi f.hj f.hx f.ha f.hk uz uw sum g t.qb t.qz
  have e1 := S.third109 f.hi f.hj f.hx f.ha f.hk uz uw (show q+p=S.F by omega) r t.pb t.pz
  have := t.lower
  have := t.tall
  rw [show j=0 by omega] at g
  rw [show I=0 by omega] at r
  exact ⟨⟨_,_,g⟩,_,_,r⟩

theorem rowsA110 (f : S.Mix109 a b x y c (M+1) l 0 0) (sum : p+q=S.F)
    (t : S.Pair110 x y a c b p q l M 0) : ∃ H D, RowsA110 x y c b M l H D := by
  have pair := S.mixPair109 f
  obtain ⟨⟨i,h,g⟩,⟨j,n,r⟩⟩ := S.axes110 f.toFrame t sum pair.1 pair.2
  have low := t.lower
  have tall := t.tall
  obtain ⟨H,C,e0,_,v0⟩ := S.rimA110 f sum g (m:=M) (by simpa using t.qz) (by omega)
  obtain ⟨D,B,e1,_,v1⟩ := S.rimA110 (S.mixAxis109 f) (by omega : q+p=S.F)
    (S.stripFlip109 r) (m:=2) (by simpa using S.stripFlip109 t.pz) (by omega)
  simp only [Nat.zero_add,Nat.mul_one] at v0 v1
  have d0 := predMult x (show 0<M by omega)
  have d1 := predMult y (show 0<l by omega)
  have d2 := predMult c (show 0<M by omega)
  have fe := f.eq
  have sw : x+y=a+c := by simpa using f.swap
  have qb := t.qb.eq
  have qz := t.qz.eq
  rw [show B=1 by omega] at e1
  rw [show C=M-1 by omega] at e0
  simp [xyz109] at qb qz e0 e1 fe
  simp only [multValue] at qb qz e0 e1 fe d0 d1 d2
  refine ⟨(H:Int)+1,(D:Int),?_⟩
  unfold RowsA110
  simp only [Int.add_mul,Int.sub_mul,Int.one_mul]
  omega
end P20.NS
