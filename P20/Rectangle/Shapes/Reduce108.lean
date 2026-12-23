module

public import P20.Rectangle.Shapes.Pick108

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c : Int} {k l d e m n R V T W : Nat} {L G : List Int}

theorem oppositeEnds108 (asym : S.AS)
    (t : S.Stair108 a b x y c k l d e R V)
    (u : S.Stair108 b a y x c l k n m T W)
    (h : e=l) (q : m=k) : d=2 ∨ n=2 := by
  have w := (S.cornerPF108 asym (S.flipAxis108 t.toRect108) t.ey u.ey).mp ⟨h,q⟩
  by_cases p : d=2 ∨ n=2
  · exact p
  obtain ⟨j,r,v,hj,le,z⟩ := S.second108 t w.1 h (by have := t.wide;omega)
  obtain ⟨i,s,w',hi,lt,z'⟩ := S.second108 u w.2 q (by have := u.wide;omega)
  have := (S.stairCompare108 t u z (pointRev108 z') t.kl (by decide) le t.ll (by decide) lt).2.2
  omega

def Short108 (a b x y c : Int) (k l : Nat) :=
  S.Rect108 a b x y c k l ∧ (∃ r v, Point108 a x y 1 1 r v c) ∧
  S.End108 b x y k ∧ S.End108 b y x l

theorem shortOfUse108 (t : S.Rect108 a b x y c k l) (h : S.Uses (x+y) a) :
    S.Short108 a b x y c k l := by
  have u := S.flipAxis108 t
  have z := S.flipRow108 t
  obtain ⟨i,hi⟩ := S.endpoint108 t
  obtain ⟨j,hj⟩ := S.endpoint108 u
  obtain ⟨r,hr⟩ := S.endpoint108 z
  obtain ⟨s,hs⟩ := S.endpoint108 (S.flipAxis108 z)
  have a1 := (S.endOne108 t hi).mpr h
  have a2 := (S.endOne108 u hj).mpr (by rw [Int.add_comm];exact h)
  have := S.diagonal108 t hi hs
  have := S.diagonal108 u hj hr
  have := t.kl
  have := t.ll
  subst i
  exact ⟨t,S.endWord108 t hi,by rw [show k=r by omega];exact hr,
    by rw [show l=s by omega];exact hs⟩

def Long108 (a b x y c : Int) (k l : Nat) :=
  ∃ d e m n R V T W, S.Stair108 a b x y c k l d e R V ∧
    S.Stair108 b a y x c l k n m T W ∧
    (d=k ∨ n=l) ∧ (e=l ∨ m=k) ∧ (e=l → m=k → d=2 ∨ n=2)

theorem longOfStairs108 (asym : S.AS) (h : S.Stairs108 a b x y c k l) :
    S.Long108 a b x y c k l := by
  obtain ⟨d,e,m,n,R,V,T,W,t,u⟩ := h
  exact ⟨d,e,m,n,R,V,T,W,t,u,S.diagonal108 t.toRect108 t.dx u.dx,
    S.diagonal108 (S.flipAxis108 t.toRect108) t.ey u.ey,S.oppositeEnds108 asym t u⟩

theorem rectSplit108 (asym : S.AS) (t : S.Rect108 a b x y c k l) :
    S.Short108 a b x y c k l ∨ S.Short108 b a x y c k l ∨
    S.Long108 a b x y c k l ∨ S.Long108 b a x y c k l := by
  by_cases ha : S.Uses (x+y) a
  · exact .inl (S.shortOfUse108 t ha)
  by_cases hb : S.Uses (x+y) b
  · exact .inr (.inl (S.shortOfUse108 (S.flipRow108 t) hb))
  exact .inr (.inr ((S.chooseStairs108 t ha hb).imp
    (S.longOfStairs108 asym) (S.longOfStairs108 asym)))

def Outer108 (a b x y : Int) (k l : Nat) (p : Int) :=
  S.P p ∧ p+a≠mult x k ∧ p+b≠mult x k ∧ p+a≠mult y l ∧ p+b≠mult y l

theorem outer108 (t : S.LargeAS L G) (r : S.Rect108 a b x y c k l) :
    ∃ p, S.Outer108 a b x y k l p ∧ S.Outer108 a b x y k l (S.F-p) := by
  apply Classical.byContradiction
  intro no
  have sub : ∀ p∈L, p∈[mult x k-a,mult x k-b,mult y l-a,mult y l-b] := by
    intro p mp
    have hp := (t.complete.2 _).mp mp
    have := r.eq
    apply Classical.byContradiction
    intro n
    simp at n
    exact no ⟨p,⟨hp,by omega,by omega,by omega,by omega⟩,
      S.reflect t.asym hp,by omega,by omega,by omega,by omega⟩
  have q := subLength _ _ t.complete.1 sub
  simp only [List.length_cons,List.length_nil] at q
  have := t.big
  omega
end P20.NS
