module

public import P20.Rectangle.Stairs.Corner110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

def wtA110 (i j h n : Nat) : Int := -4*i+30*j+16*h+10*n
def wtC110 (i j h n : Nat) : Int := 8*i+30*j+24*h+14*n

theorem shortDiv110 {b z : Int} (lo : -b<z) (hi : z<2*b) (pos : 0<b)
    (div : b ∣ z) : z=0 ∨ z=b := by
  obtain ⟨t,rfl⟩ := div
  by_cases ng : t≤ -1
  · have := Int.mul_le_mul_of_nonneg_left ng (Int.le_of_lt pos)
    simp only [Int.mul_neg,Int.mul_one] at this
    omega
  by_cases big : 2≤t
  · have := Int.mul_le_mul_of_nonneg_left big (Int.le_of_lt pos)
    omega
  rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;> simp

theorem shapes110 (t : Corner110 l i j h n) :
    (j=0 ∧ n=0 ∧ i+h=5) ∨ (i=0 ∧ n=0 ∧ j+h=l) ∨
    (j=0 ∧ h=0 ∧ i+n=6 ∧ 1≤n) ∨ (i=0 ∧ h=0 ∧ j+n=l+1 ∧ 1≤n) := by
  obtain ⟨sep,no,di,dj,dh,dn⟩ := t
  unfold Fit110 at *
  by_cases g : 5≤i+h
  · have j0 : j=0 := Nat.eq_zero_of_not_pos fun x0 => by have := dj x0;omega
    have n0 : n=0 := Nat.eq_zero_of_not_pos fun x0 => by have := dn x0;omega
    refine .inl ⟨j0,n0,?_⟩
    by_cases x0 : 0<i
    · have := di x0;omega
    have := dh (by omega);omega
  by_cases z : l≤j+h
  · have i0 : i=0 := Nat.eq_zero_of_not_pos fun x0 => by have := di x0;omega
    have n0 : n=0 := Nat.eq_zero_of_not_pos fun x0 => by have := dn x0;omega
    refine .inr (.inl ⟨i0,n0,?_⟩)
    by_cases x0 : 0<j
    · have := dj x0;omega
    by_cases hh : 0<h
    · have := dh hh;omega
    omega
  have pos : 0<n := by omega
  have small := dn pos
  by_cases e : 5<i+n
  · have j0 : j=0 := Nat.eq_zero_of_not_pos fun x0 => by have := dj x0;omega
    have h0 : h=0 := Nat.eq_zero_of_not_pos fun x0 => by have := dh x0;omega
    exact .inr (.inr (.inl ⟨j0,h0,by omega,pos⟩))
  have i0 : i=0 := Nat.eq_zero_of_not_pos fun x0 => by have := di x0;omega
  have h0 : h=0 := Nat.eq_zero_of_not_pos fun x0 => by have := dh x0;omega
  exact .inr (.inr (.inr ⟨i0,h0,by omega,pos⟩))

theorem limits110 (t : Corner110 l i j h n) :
    i≤5 ∧ h≤5 ∧ n≤6 ∧ j+h≤l ∧ j+n≤l+1 ∧ (h=0 ∨ n=0) ∧ (i=0 ∨ j=0) := by
  have sh := shapes110 t
  obtain ⟨sep,_,di,dj,dh,dn⟩ := t
  unfold Fit110 at *
  rcases sh with g|g|g|g
  · by_cases hi : 0<i
    · have := di hi;omega
    have := dh (by omega);omega
  · by_cases hj : 0<j
    · have := dj hj;omega
    by_cases hh : 0<h
    · have := dh hh;omega
    omega
  · by_cases hi : 0<i
    · have := di hi;omega
    have := dn (by omega);omega
  by_cases hj : 0<j
  · have := dj hj;omega
  have := dn (by omega);omega

theorem cutA110 (le : 4≤l) (eq : b=30*(l:Int)-34) (t : Corner110 l i j h n)
    (div : b ∣ wtA110 i j h n-18) :
    i=3 ∧ j=0 ∧ h=0 ∧ n=3 := by
  have bounds := limits110 t
  have sh := shapes110 t
  clear t
  unfold wtA110 at div
  have v0 := shortDiv110 (by omega) (by omega) (by omega) div
  rcases sh with g|g|g|g <;> omega

theorem cutC110 (le : 4≤l) (eq : b=30*(l:Int)-34) (t : Corner110 l i j h n)
    (div : b ∣ wtC110 i j h n-10) :
    i=0 ∧ j+4=l ∧ h=4 ∧ n=0 := by
  have bounds := limits110 t
  have sh := shapes110 t
  clear t
  unfold wtC110 at div
  have v0 := shortDiv110 (by omega) (by omega) (by omega) div
  rcases sh with g|g|g|g <;> omega

theorem cutX110 (le : 4≤l) (eq : b=30*(l:Int)-34) (t : Corner110 l i j h n)
    (div : b ∣ wtA110 i j h n+36) :
    i=0 ∧ ((j+4=l ∧ h=0 ∧ n=5) ∨ (j+5=l ∧ h=5 ∧ n=0)) := by
  have bounds := limits110 t
  have sh := shapes110 t
  clear t
  unfold wtA110 at div
  have v0 := shortDiv110 (by omega) (by omega) (by omega) div
  rcases sh with g|g|g|g <;> omega
end P20.NS
