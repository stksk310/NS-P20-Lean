module

public import P20.MissingColour.Saturated

@[expose] public section

namespace P20.NS
def press5 (a b c d : Int) := 0<b ∨ 0<a+b ∨ c≤a+b+d

theorem fivePress {a b c d e : Int}
    (sum : a+b+c+d+e=1)
    (s0 : press5 d e a 1) (s1 : press5 e a b 0)
    (s2 : press5 a b c 0) (s3 : press5 b c d 1) (s4 : press5 c d e 0)
    (z : ¬ (a≤1 ∧ b≤0 ∧ 0≤c)) :
    (e<0 ∧ d+e≤0 ∧ d+e<a) ∧ (c<0 ∧ b+c≤0 ∧ b+c<d) := by
  unfold press5 at *
  omega

theorem pressure {a b c h : Int} {m n : Nat} (pos : 0<m) (le : m≤n)
    (e : c≤b*n+a*m+h) :
    press5 a b c h ∧ (b<0 → a+b≤0 → m<n → c<a+b+h) := by
  have low (x : b≤0) (y : a+b≤0) (k : Int) (d : k≤(n:Int)-m) :
      c≤a+b+b*k+h := by
    have r := Int.mul_le_mul_of_nonneg_right d (Int.neg_nonneg_of_nonpos x)
    have s := Int.mul_le_mul_of_nonneg_left
      (show (1:Int)≤m by omega) (Int.neg_nonneg_of_nonpos y)
    rw [Int.mul_neg,Int.mul_neg,Int.sub_mul,Int.mul_comm k,Int.mul_comm (n:Int),
      Int.mul_comm (m:Int)] at r
    rw [Int.neg_mul,Int.neg_mul,Int.mul_one,Int.add_mul] at s
    omega
  constructor
  · unfold press5
    by_cases x : b≤0
    · by_cases y : a+b≤0
      · have := low x y 0 (by omega); rw [Int.mul_zero] at this; omega
      · omega
    · omega
  · intro h1 h2 h3
    have := low (by omega) h2 1 (by omega)
    rw [Int.mul_one] at this
    omega
end P20.NS
