module

public import P20.Rectangle.Stairs.Cut110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

theorem cornerRow110 {A B : Nat} (sw : x+y=a+c)
    (eq : mult x A+mult y B-a+b=Word110 x y a c i j h n) :
    b ∣ ((i:Int)+h+1-A)*x+((j:Int)+h+1-B)*y+((n:Int)-h-1)*c := by
  have e0 := congrArg (fun t => (h:Int)*t) sw
  simp only [Int.mul_add] at e0
  simp only [Word110,multValue] at eq
  refine ⟨1,?_⟩
  simp only [Int.sub_mul,Int.add_mul,Int.mul_one,Int.one_mul]
  omega

theorem weightA110 {r s t H D L : Int} (f : S.Frame a b x y c) (sw : x+y=a+c)
    (rows : RowsA110 x y c b 4 L H D) (div : b ∣ r*x+s*y+t*c) : b ∣ -4*r+30*s+10*t := by
  obtain ⟨h1,_,h3⟩ := rows
  have eq := S.determinant110 (r:=5) (s:=3) (t:=-7) (D:=r) (E:=s) (F:=t)
    (G:=0) (H:=-2) (I:=6) f sw ⟨1,by rw [Int.mul_one];omega⟩ div
    ⟨D,by rw [Int.mul_comm b];omega⟩
  apply replace110 eq
  unfold det110
  rw [Int.mul_zero]
  omega

theorem weightC110 {r s t H D L : Int} (f : S.Frame a b x y c) (sw : x+y=a+c)
    (rows : RowsC110 x y c b 4 L H D) (div : b ∣ r*x+s*y+t*c) : b ∣ 8*r+30*s+14*t := by
  obtain ⟨h1,_,h3⟩ := rows
  have eq := S.determinant110 (r:=-1) (s:=-3) (t:=7) (D:=r) (E:=s) (F:=t)
    (G:=5) (H:=1) (I:=-5) f sw ⟨1,by rw [Int.mul_one];omega⟩ div
    ⟨D,by rw [Int.mul_comm b];omega⟩
  apply replace110 (times110 eq (-1))
  unfold det110
  omega
theorem noHalf110 (eq : b=30*(l:Int)-34) (le : 4≤l) (r : b ∣ 15*(l:Int)-17) : False := by
  have := shortDiv110 (by omega) (by omega) (by omega) r
  omega

theorem halveA110 {H D : Int} (f : S.Frame a b x y c) (sw : x+y=a+c)
    (eq : b=30*(l:Int)-34) (le : 4≤l)
    (rows : RowsA110 x y c b 4 l H D) (even : 6*c-2*y=2*b) : False := by
  obtain ⟨h1,h2,h3⟩ := rows
  have dv := S.determinant110 (r:=5) (s:=3) (t:=-7) (D:=1) (E:=l) (F:=-3)
    (G:=0) (H:=-1) (I:=3) f sw ⟨1,by rw [Int.mul_one];omega⟩
    ⟨H,by rw [Int.mul_comm b];omega⟩ ⟨1,by rw [Int.mul_one];omega⟩
  apply noHalf110 eq le
  apply replace110 dv
  unfold det110
  rw [Int.mul_zero]
  omega

theorem halveC110 {H D : Int} (f : S.Frame a b x y c) (sw : x+y=a+c)
    (eq : b=30*(l:Int)-34) (le : 4≤l)
    (rows : RowsC110 x y c b 4 l H D) (odd : 5*x+y-5*c=b) : False := by
  obtain ⟨h1,h2,h3⟩ := rows
  have dv := S.determinant110 (r:=-3) (s:=-2) (t:=6) (D:=1) (E:=l) (F:=-3)
    (G:=5) (H:=1) (I:=-5) f sw ⟨0,by rw [Int.mul_zero];omega⟩
    ⟨H,by rw [Int.mul_comm b];omega⟩ ⟨1,by rw [Int.mul_one];omega⟩
  apply noHalf110 eq le
  apply replace110 (times110 dv (-1))
  unfold det110
  omega
end P20.NS
