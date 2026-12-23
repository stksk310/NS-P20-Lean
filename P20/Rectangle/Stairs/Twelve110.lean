module

public import P20.Rectangle.Stairs.Volume110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

def extra110 (x y z b : Int) (k l d : Nat) :=
  [mult y (l-(k-1))+mult z (k-1+d)-b, mult x (k-1-1)+mult z (2+d)-b]

theorem extraMem110 (s : S.Canon110 x y z w b p q k l d) :
    p∈extra110 x y z b k l d ∧ q∈extra110 x y z b k l d := by
  obtain ⟨M,rfl,g⟩ := s
  have e0 := g.pb.eq
  have e1 := g.qb.eq
  simp only [xyz109,zeroMult] at e0 e1
  simp only [extra110,Nat.add_sub_cancel,List.mem_cons,List.not_mem_nil]
  omega

theorem extraOrder110 (s : S.Order110 x y z w b p q k l d ∨ S.Order110 x y z w b q p k l d) :
    p ∈ extra110 x y z b k l d ++ extra110 y x z b l k d := by
  rw [List.mem_append]
  rcases s with (t|t)|(t|t)
  · exact .inl (S.extraMem110 t).1
  · exact .inr (S.extraMem110 t).1
  · exact .inl (S.extraMem110 t).2
  exact .inr (S.extraMem110 t).2

theorem twelve110 {L G} (big : S.LargeAS L G) (f : S.Mix109 a b x y c k l 0 0) :
    L.length≤12 := by
  let base := [mult x k-a,mult x k-b,mult y l-a,mult y l-b]
  let left := extra110 x y a b k l 0 ++ extra110 y x a b l k 0
  let right := extra110 x y c b k l 1 ++ extra110 y x c b l k 1
  have count : (base++(left++right)).length=12 := rfl
  rw [←count]
  apply subLength _ _ big.complete.1
  intro r hr
  have hp := (big.complete.2 _).mp hr
  rw [List.mem_append,List.mem_append]
  by_cases e0 : r∈base
  · exact .inl e0
  simp only [base,List.mem_cons,List.not_mem_nil] at e0
  have h0 := f.eq
  have o : S.Outer108 a b x y k l r := ⟨hp,by omega,by omega,by omega,by omega⟩
  have hq := S.reflect big.asym hp
  have t : S.Outer108 a b x y k l (S.F-r) := ⟨hq,by omega,by omega,by omega,by omega⟩
  have ne := S.outsideNe109 big (S.shortOfUse108 f.toRect108 (S.mixPair109 f).1) o
  have sum : r+(S.F-r)=S.F := by omega
  rcases S.mixBand109 f o t sum with s|s
  · exact .inr (.inl (S.extraOrder110 (S.pairA110 f hp hq sum (by omega) s).2.2))
  exact .inr (.inr (S.extraOrder110 (S.pairC110 f hp hq sum (by omega) s).2.2))
end P20.NS
