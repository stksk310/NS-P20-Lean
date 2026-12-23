module

public import P20.Rectangle.Flat.Link113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z v A a b c x d : Int}

structure Stage113 (g : List Int) (a b c x d A : Int) : Prop
    extends S.Triad113 a b c x d A where
  count : S.inp g A=3
  pos : S.mem (S.F-A+d) ∧ 0<S.F-A+d ∧ ¬ S.Uses (S.F-A+d) d
  shape : (∃ y, S.Atom y ∧ y≠d ∧ S.Single (S.F-A+d) y) ∨
    ∃ i j, (i=a ∨ i=b ∨ i=c) ∧ (j=a ∨ j=b ∨ j=c) ∧ i≠j ∧
      S.Both i j (S.F-A+d) ∧ S.Both i j (S.F-A+d+i) ∧ S.Both i j (S.F-A+d+j)
  apart : ∀ i j, S.Atom i → S.Atom j →
    (i=a ∨ i=b ∨ i=c) → (j=a ∨ j=b ∨ j=c) → i≠j →
    S.Together (A+x) i j → S.Together (A+d) i j → False
  isle : ∀ i j, S.Atom i → S.Atom j →
    (i=a ∨ i=b ∨ i=c) → (j=a ∨ j=b ∨ j=c) → i≠j →
    S.isle113 A x d i → S.isle113 A x d j → False
  mirror : ∀ i j, S.Atom i → S.Atom j →
    (i=a ∨ i=b ∨ i=c) → (j=a ∨ j=b ∨ j=c) → i≠j →
    A-j≠S.F-(A-i) → S.occ g (S.F-A+i+j)=2

theorem stage113 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (h : S.Triple113 g x) : ∃ a b c d A, S.Stage113 g a b c x d A := by
  obtain ⟨a,b,c,d,A,f,n⟩ := S.triad113 t h
  refine ⟨a,b,c,d,A,f,n,S.common113 t f,S.commonSupport113 t vis nc f n,
    fun _ _ => S.disjoint113 t nc f,fun _ _ => S.compareIsles113 f,?_⟩
  intro i j hi hj mi mj ne co
  rw [show S.F-A+i+j=S.F-(A-i)+j by omega]
  exact S.mirrorTwo113 t vis nc f.hj (S.triEntry113 f hi mi) (by simpa using n) hj ne
    (by rw [Int.sub_add_cancel];exact (f.rows j hj).mpr mj) (by simpa using co)

def StageCase113 := ∀ S : NS, ∀ l g, S.LargeAS l g → S.Visible107 l g →
  S.NoCross → ∀ a b c x d A, S.Stage113 g a b c x d A → False

theorem stageEquiv113 : StageCase113 ↔ ThreeCase113 := by
  constructor
  · intro u S l g t vis nc x h _ _
    obtain ⟨a,b,c,d,A,f⟩ := S.stage113 t vis nc h
    exact u S l g t vis nc a b c x d A f
  intro u S l g t vis nc a b c x d A f
  have e := S.triEntry113 f.toTriad113 f.ha (.inl rfl)
  have tri : S.Triple113 g x := ⟨f.hj,_,_,e,by simpa using f.count⟩
  apply u S l g t vis nc x tri (fun _ h => S.only113 t nc tri h)
  intro p i w
  exact S.mono113 t nc f.hj w (by rw [S.sameColumn f.hj w e,Int.sub_add_cancel];exact f.count)

theorem conclude113 (u : StageCase113) (w : AfterTwo113)
    (a : AlignedVisible107) (e : ExchangeCase) : P20.Goal :=
  complete113 (stageEquiv113.mp u) w a e

end
end P20.NS
