module

public import P20.Rectangle.Stairs.Rows110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

theorem rowsC110 (f : S.Mix109 a b x y c (M+1) l 0 0) (sum : p+q=S.F)
    (t : S.Pair110 x y c a b p q l M 1) : ∃ H D, RowsC110 x y c b M l H D := by
  have pair := S.mixPair109 f
  obtain ⟨⟨i,h,g⟩,⟨j,n,r⟩⟩ := S.axes110 (S.turn109 f.toFrame) t sum pair.2 pair.1
  have low := t.lower
  have tall := t.tall
  obtain ⟨H,C,e0,_,v0⟩ := S.rimC110 f sum g (m:=2) (by simpa using t.qb) (by omega)
  obtain ⟨D,B,e1,_,v1⟩ := S.rimC110 (S.mixAxis109 f) (by omega : q+p=S.F)
    (S.stripFlip109 r) (m:=M) (by simpa using S.stripFlip109 t.pb) (by omega)
  simp only [Nat.zero_add,Nat.mul_one] at v0 v1
  have d0 := predMult x (show 0<M by omega)
  have d1 := predMult y (show 0<l by omega)
  have d2 := predMult a (show 0<M by omega)
  have fe := f.eq
  have sw : x+y=a+c := by simpa using f.swap
  have qb := t.qb.eq
  have qz := t.qz.eq
  rw [show B=M+1 by omega] at e1
  rw [show C=3 by omega] at e0
  simp [xyz109] at qb qz e0 e1 fe
  simp only [multValue] at qb qz e0 e1 fe d0 d1 d2
  have lin : (M:Int)*x+(M:Int)*y=(M:Int)*a+(M:Int)*c := by
    rw [←Int.mul_add,←Int.mul_add,sw]
  refine ⟨(H:Int)+1,(D:Int)+1,?_⟩
  unfold RowsC110
  simp only [Int.add_mul,Int.sub_mul,Int.one_mul]
  omega
end P20.NS
