module

public import P20.Rectangle.Stairs.Weight110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

theorem endA110 {H D : Int} (f : S.Mix109 a b x y c 5 l 0 0)
    (eq : b=30*(l:Int)-34) (le : 4≤l) (rows : RowsA110 x y c b 4 l H D)
    (full : S.Full110 a b x y c 5 l) (asym : S.AS) :
    mult y l-a+b=3*x+3*c := by
  have sw : x+y=a+c := by simpa using f.swap
  obtain ⟨i,j,h,n,g,t⟩ := S.corner110 f full asym f.ya
  have r := S.weightA110 f.toFrame sw rows (cornerRow110 (A:=0) (B:=l) (i:=i)
    (j:=j) (h:=h) (n:=n) sw (by rw [zeroMult,Int.zero_add];exact g))
  have div := Int.dvd_add r (show b ∣ b from ⟨1,by simp⟩)
  obtain ⟨rfl,rfl,rfl,rfl⟩ := cutA110 le eq t (replace110 div (by unfold wtA110;omega))
  simp only [Word110,multValue] at g ⊢
  omega

theorem lastA110 {H D : Int} (f : S.Mix109 a b x y c 5 l 0 0)
    (eq : b=30*(l:Int)-34) (le : 4≤l) (rows : RowsA110 x y c b 4 l H D)
    (full : S.Full110 a b x y c 5 l) (asym : S.AS) : False := by
  have sw : x+y=a+c := by simpa using f.swap
  have ey := S.endA110 f eq le rows full asym
  obtain ⟨i,j,h,n,g,t⟩ := S.corner110 f full asym f.xa
  have r := S.weightA110 f.toFrame sw rows (cornerRow110 (A:=5) (B:=0) (i:=i)
    (j:=j) (h:=h) (n:=n) sw (by rw [zeroMult,Int.add_zero];exact g))
  obtain ⟨rfl,alt⟩ := cutX110 le eq t (replace110 r (by unfold wtA110;omega))
  apply S.halveA110 f.toFrame sw eq le rows
  obtain ⟨r1,r2,r3⟩ := rows
  rcases alt with ⟨j0,rfl,rfl⟩|⟨j0,rfl,rfl⟩
  · rw [←j0,mult_split] at ey
    simp only [Word110,multValue] at g ey
    omega
  rw [←j0,mult_split] at ey
  simp only [Word110,multValue] at g ey
  omega

theorem lastC110 {H D : Int} (f : S.Mix109 a b x y c 5 l 0 0)
    (eq : b=30*(l:Int)-34) (le : 4≤l) (rows : RowsC110 x y c b 4 l H D)
    (full : S.Full110 a b x y c 5 l) (asym : S.AS) : False := by
  have sw : x+y=a+c := by simpa using f.swap
  obtain ⟨i,j,h,n,g,t⟩ := S.corner110 f full asym f.ya
  have r := S.weightC110 f.toFrame sw rows (cornerRow110 (A:=0) (B:=l) (i:=i)
    (j:=j) (h:=h) (n:=n) sw (by rw [zeroMult,Int.zero_add];exact g))
  have div := Int.dvd_add r (show b ∣ b from ⟨1,by simp⟩)
  obtain ⟨rfl,j0,rfl,rfl⟩ := cutC110 le eq t (replace110 div (by unfold wtC110;omega))
  apply S.halveC110 f.toFrame sw eq le rows
  rw [←j0,mult_split] at g
  simp only [Word110,multValue] at g
  omega
end P20.NS
