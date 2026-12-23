module

public import P20.Rectangle.Stairs.RowsC110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

macro "poly110" : tactic => `(tactic| (simp only [Int.sub_eq_add_neg, Int.mul_neg, Int.neg_mul, Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.mul_assoc, Int.mul_left_comm, show (2:Int)=1+1 by decide, show (3:Int)=1+1+1 by decide, Int.mul_comm] ; omega))

theorem times110 {z b : Int} (r : b ∣ z) (x : Int) : b ∣ x*z := by
  obtain ⟨k,rfl⟩ := r
  exact ⟨x*k,by rw [Int.mul_left_comm]⟩

theorem primitive110 (f : S.Frame a b x y c) (sw : x+y=a+c)
    (hx : b ∣ z*x) (hy : b ∣ z*y) (hc : b ∣ z*c) : b ∣ z := by
  have ha : b ∣ z*a := by
    rw [show a=x+y-c by omega,Int.mul_sub,Int.mul_add]
    exact Int.dvd_sub (Int.dvd_add hx hy) hc
  have aux (g : Int) (m0 : S.mem g) : b ∣ z*g := by
    obtain ⟨A,B,I,J,C,h0⟩ := S.factor5 f m0
    simp only [word5,multValue] at h0
    rw [h0,Int.mul_add,Int.mul_add,Int.mul_add,Int.mul_add,
      Int.mul_left_comm z (A:Int),Int.mul_left_comm z (B:Int),Int.mul_left_comm z (I:Int),
      Int.mul_left_comm z (J:Int),Int.mul_left_comm z (C:Int)]
    exact Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_add (times110 ha _)
      (times110 (show b ∣ z*b from ⟨z,Int.mul_comm _ _⟩) _)) (times110 hx _))
      (times110 hy _)) (times110 hc _)
  have := Int.dvd_sub (aux (S.F+2) (S.tail (by omega))) (aux (S.F+1) (S.tail (by omega)))
  rwa [←Int.mul_sub,show S.F+2-(S.F+1)=1 by omega,Int.mul_one] at this

def det110 (r s t d e f g h i : Int) :=
  (e*i-f*h)*r+(t*h-s*i)*d+(s*f-t*e)*g

theorem replace110 {r s b : Int} (h : b ∣ r) (e : r=s) : b ∣ s := e ▸ h

theorem determinant110 {r s t D E F G H I : Int}
    (f : S.Frame a b x y c) (sw : x+y=a+c)
    (h1 : b ∣ r*x+s*y+t*c) (h2 : b ∣ D*x+E*y+F*c) (h3 : b ∣ G*x+H*y+I*c) :
    b ∣ det110 r s t D E F G H I := by
  apply S.primitive110 f sw
  · have h0 := Int.dvd_add (Int.dvd_add (times110 h1 (E*I-F*H)) (times110 h2 (t*H-s*I)))
      (times110 h3 (s*F-t*E))
    apply replace110 h0
    unfold det110;poly110
  · have h0 := Int.dvd_add (Int.dvd_add (times110 h1 (F*G-D*I)) (times110 h2 (r*I-t*G)))
      (times110 h3 (t*D-r*F))
    apply replace110 h0
    unfold det110;poly110
  have h0 := Int.dvd_add (Int.dvd_add (times110 h1 (D*H-E*G)) (times110 h2 (s*G-r*H)))
    (times110 h3 (r*E-s*D))
  apply replace110 h0
  unfold det110;poly110
end P20.NS
