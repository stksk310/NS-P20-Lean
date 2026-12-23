module

public import P20.Rectangle.Stairs.Four110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

theorem fix110 {L G} (big : S.LargeAS L G)
    (f : S.Mix109 a b x y c (M+1) l 0 0)
    (le : M≤l) (low : 4≤M) (full : S.Full110 a b x y c (M+1) l)
    (div : b ∣ size110 M l) : M=4 ∧ b=30*(l:Int)-34 ∧ L.length=6 := by
  have bound := S.twelve110 big f
  have bp := f.hx.2.1
  have r := S.volume110 big.asym big.complete f le full
  have eq := congrArg Int.ofNat r
  simp only [Int.ofNat_eq_coe,Int.toNat_of_nonneg (Int.le_of_lt bp),Int.natCast_add,
    Int.natCast_mul,Int.natCast_one,show ((l-M:Nat):Int)=(l:Int)-M by omega,show ((2:Nat):Int)=2 by decide] at eq
  let N := 2*(stairSum110 M:Int)+((l:Int)-M)*(((M:Int)+1)*((M:Int)+2))
  have hn : 3*N=2*(M:Int)*(M+1)*(M+2)+3*((l:Int)-M)*(((M:Int)+1)*(M+2)) := by
    unfold N
    rw [Int.mul_add,Int.mul_left_comm 3 2,stairFormula110]
    poly110
  have := squeeze110 (m:=M) (L:=l) (r:=L.length) (by omega) (by omega) hn div bp
    (by unfold N;omega) (by omega) (by omega)
  omega
end P20.NS
