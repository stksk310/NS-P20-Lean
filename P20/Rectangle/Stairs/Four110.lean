module

public import P20.Rectangle.Stairs.Index110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

theorem sizeBounds110 {m L N : Int} (hm : 4≤m) (hl : m≤L)
    (hn : 3*N=2*m*(m+1)*(m+2)+3*(L-m)*((m+1)*(m+2))) :
    0<size110 m L ∧ size110 m L<2*N ∧
    (m=4 → size110 m L=N+6) ∧ (5≤m → N+12<size110 m L) := by
  have h0 := Int.mul_nonneg (show 0≤m by omega) (show 0≤m by omega)
  have h1 := Int.mul_nonneg (show 0≤m+1 by omega) (show 0≤m+2 by omega)
  have h2 := Int.mul_nonneg (show 0≤L-m by omega) h1
  have h3 := Int.mul_nonneg (show 0≤m by omega) h1
  have eq : size110 m L=(L-m)*((m+1)*(m+2))+m*(m+1)*(m+2)-2*(m*m)-m+2 := by
    unfold size110;poly110
  have e0 : m*(m+1)*(m+2)=m*(m*m)+3*(m*m)+2*m := by poly110
  have e1 : 3*N=2*(m*(m+1)*(m+2))+3*((L-m)*((m+1)*(m+2))) := by
    rw [hn];poly110
  have h4 := Int.mul_nonneg (show 0≤m by omega) h0
  refine ⟨by omega,by omega,?_,?_⟩
  · intro me
    subst m
    omega
  intro ge
  let t := m-5
  have t0 : 0≤t := by unfold t;omega
  have t1 := Int.mul_nonneg t0 t0
  have t2 := Int.mul_nonneg t0 t1
  have v0 : m*(m*m)-3*(m*m)-m+6=t*(t*t)+12*(t*t)+44*t+51 := by
    unfold t
    rw [show (5:Int)=3+2 by decide,show (12:Int)=3*(2+2) by decide,
      show (44:Int)=2*2*(3*3+2) by decide,show (51:Int)=3*(3*(3+2)+2) by decide,
      show (6:Int)=3*2 by decide]
    poly110
  omega

theorem squeeze110 {m L N b r : Int} (hm : 4≤m) (hl : m≤L)
    (hn : 3*N=2*m*(m+1)*(m+2)+3*(L-m)*((m+1)*(m+2)))
    (div : b ∣ size110 m L) (bp : 0<b) (rb : b=N+r) (lo : 0≤r) (hi : r≤12) :
    m=4 ∧ b=30*L-34 ∧ r=6 := by
  obtain ⟨pos,lt,eq,big⟩ := sizeBounds110 hm hl hn
  obtain ⟨j,hj⟩ := div
  have je : j=1 := by
    by_cases g : j≤0
    · have := Int.mul_nonneg (show 0≤b by omega) (show 0≤ -j by omega)
      rw [Int.mul_neg] at this
      omega
    by_cases ge : 2≤j
    · have := Int.mul_le_mul_of_nonneg_left ge (show 0≤b by omega)
      omega
    omega
  rw [je,Int.mul_one] at hj
  have me : m=4 := by
    by_cases h0 : 5≤m
    · have := big h0
      omega
    omega
  have := eq me
  subst m
  unfold size110 at hj
  omega
end P20.NS
