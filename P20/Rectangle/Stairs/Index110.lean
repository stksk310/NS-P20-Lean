module

public import P20.Rectangle.Stairs.Det110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

def size110 (m l : Int) := l*(m+1)*(m+2)-2*m*m-m+2

theorem divSize110 {m L H D : Int} (f : S.Frame a b x y c) (sw : x+y=a+c)
    (r : RowsA110 x y c b m L H D ∨ RowsC110 x y c b m L H D) :
    b ∣ size110 m L := by
  rcases r with ⟨r,s,t⟩|⟨r,s,t⟩
  · have h0 := S.determinant110 (r:=m+1) (s:=3) (t:=-(m+3)) (D:=1) (E:=L) (F:=-(m-1))
      (G:=0) (H:=-2) (I:=m+2) f sw
      ⟨1,by rw [Int.mul_one,Int.neg_mul];omega⟩
      ⟨H,by rw [Int.one_mul,Int.neg_mul,Int.mul_comm b];omega⟩
      ⟨D,by rw [Int.zero_mul,Int.neg_mul,Int.mul_comm b];omega⟩
    apply replace110 h0
    unfold det110 size110
    poly110
  have h0 := S.determinant110 (r:=-1) (s:=-(m-1)) (t:=m+3) (D:=1) (E:=L) (F:=-3)
    (G:=m+1) (H:=1) (I:=-(m+1)) f sw
    ⟨1,by rw [Int.mul_one,Int.neg_mul,Int.one_mul,Int.neg_mul];omega⟩
    ⟨H,by rw [Int.one_mul,Int.neg_mul,Int.mul_comm b];omega⟩
    ⟨D,by rw [Int.one_mul,Int.neg_mul,Int.mul_comm b];omega⟩
  apply replace110 (times110 h0 (-1))
  unfold det110 size110
  poly110

theorem stairFormula110 (m : Nat) :
    3*(stairSum110 m:Int)=(m:Int)*((m:Int)+1)*((m:Int)+2) := by
  induction m with
  | zero => simp [stairSum110]
  | succ m ih =>
    rw [stairSum110,Int.natCast_add,Int.natCast_mul,Int.mul_add,ih]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_succ,show ((2:Nat):Int)=2 by decide]
    poly110
end P20.NS
