module

public import P20.Rectangle.Steps.All111

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z : Nat}

def Whole111 (a b c p : Int) :=
  S.Side111 a b c p ∧ (∀ r, S.Fiber (p+a) r → 0<r c) ∧
  S.mem (S.F+b-(p+a)) ∧ S.mem (S.F+a-(p+a-c)) ∧ ¬ S.mem (S.F+a-(p+a))

theorem whole111 (asym : S.AS) (f : S.Stair108 a b x y c k l d e R V)
    (g : S.Stair108 b a y x c l k n m T W)
    (flat : S.Flat108 a x y d e) (hp : S.Outer108 a b x y k l p)
    (hq : S.PF q) (sum : p+q=S.F) (sp : S.Side111 a b c p) (sq : S.Side111 a b c q) :
    S.Whole111 a b c p :=
  ⟨sp,fun _ hr => S.allC111 asym f g flat hp sp.1 hr,
    S.via sq.2.2.1 (by omega),S.via (hq.2 _ f.hk.1 f.hk.2.1) (by omega),
    fun u0 => hq.1 (S.via u0 (by omega))⟩

def WholeCase111 := ∀ S : NS, ∀ L G, S.LargeAS L G → S.Visible107 L G →
  ∀ a b x y c k l d e n m R V T W p q,
    S.Stair108 a b x y c k l d e R V → S.Stair108 b a y x c l k n m T W →
    S.Flat108 a x y d e → S.Flat108 b y x n m → p+q=S.F →
    S.Outer108 a b x y k l p → S.Outer108 a b x y k l q →
    S.Whole111 a b c p → S.Whole111 a b c q → False

theorem wholeEquiv111 : WholeCase111 ↔ SharedCase111 := by
  constructor
  · intro u S L G big vis a b x y c k l d e n m R V T W p q f g fl gl sum hp hq sp sq
    exact u S L G big vis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g fl gl sum hp hq
      (S.whole111 big.asym f g fl hp hq.1.1 sum sp sq)
      (S.whole111 big.asym f g fl hq hp.1.1 (by omega) sq sp)
  intro u S L G big vis a b x y c k l d e n m R V T W p q f g fl gl sum hp hq sp sq
  exact u S L G big vis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g fl gl sum hp hq sp.1 sq.1

theorem complete111 (h : WholeCase111) (y0 : After108)
    (a0 : AlignedVisible107) (e0 : ExchangeCase) : P20.Goal :=
  final111 (wholeEquiv111.mp h) y0 a0 e0

end P20.NS
