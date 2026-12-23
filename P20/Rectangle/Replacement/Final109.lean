module

public import P20.Rectangle.Replacement.Band109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h : Nat}

def Tight109 (a b x y c p q : Int) (k l : Nat) :=
  ∃ u v, S.Mix109 a b x y c k l u v ∧
    (S.Band109 x y a c b p q k l u v 0 ∨ S.Band109 x y c a b p q k l v u 1)

theorem tighten109 {L G} (t : S.LargeAS L G) (r : S.Short108 a b x y c k l)
    (hp : S.Outer108 a b x y k l p) (hq : S.Outer108 a b x y k l q)
    (sum : p+q=S.F) : S.Tight109 a b x y c p q k l := by
  obtain ⟨f,⟨r,v,g⟩,_⟩ := r
  have kl := f.kl
  have ll := f.ll
  unfold Point108 at g
  rw [show (1:Nat)=0+1 by decide,nextMult x,nextMult y,zeroMult,zeroMult,Int.zero_add,Int.zero_add] at g
  cases v with
  | zero =>
    cases k with
    | zero => omega
    | succ K =>
      cases l with
      | zero => omega
      | succ L0 =>
        have h : S.Row109 a b x y c K L0 r := ⟨f,by simpa using g⟩
        exact (S.rowElim109 h hp hq sum (t.no c b f.hk f.hx)).elim
  | succ v =>
    have h : S.Mix109 a b x y c k l r v := ⟨f,by simp only [nextMult] at g ⊢;exact g⟩
    exact ⟨r,v,h,S.mixBand109 h hp hq sum⟩

def TightCase109 := ∀ T : NS, ∀ L G, T.LargeAS L G → T.Visible107 L G →
  ∀ a b x y c k l p, T.Short108 a b x y c k l →
    T.Outer108 a b x y k l p → T.Outer108 a b x y k l (T.F-p) →
    T.Tight109 a b x y c p (T.F-p) k l → False

def StairCase109 := ∀ T : NS, ∀ L G, T.LargeAS L G → T.Visible107 L G →
  ∀ a b x y c k l p, T.Pattern108 a b x y c k l → ¬T.Short108 a b x y c k l →
    T.Outer108 a b x y k l p → T.Outer108 a b x y k l (T.F-p) → False

theorem split109 : PatternsCase108 ↔ TightCase109 ∧ StairCase109 := by
  constructor
  · intro h
    constructor
    · intro T L G t v a b x y c k l p r hp hq _
      exact h T L G t v a b x y c k l p (.inl ⟨r,T.shortCover108 r⟩) hp hq
    intro T L G t v a b x y c k l p r _ hp hq
    exact h T L G t v a b x y c k l p r hp hq
  rintro ⟨u0,v0⟩ T L G t v a b x y c k l p r hp hq
  by_cases s : T.Short108 a b x y c k l
  · exact u0 T L G t v a b x y c k l p s hp hq (T.tighten109 t s hp hq (by omega))
  exact v0 T L G t v a b x y c k l p r s hp hq

theorem final109 (m : TightCase109) (s : StairCase109) (y : After108)
    (a : AlignedVisible107) (e : ExchangeCase) : P20.Goal :=
  final108 (split109.mpr ⟨m,s⟩) y a e
end P20.NS
