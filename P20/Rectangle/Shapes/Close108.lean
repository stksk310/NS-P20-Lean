module

public import P20.Rectangle.Shapes.NoMiddle108

@[expose] public section

namespace P20.NS
noncomputable section
variable (S : NS) {a b x y c : Int} {k l : Nat} {L G : List Int}

def Level108 (a b x y c : Int) (k l : Nat) :=
  ∃ d e m n R V T W, S.Stair108 a b x y c k l d e R V ∧
    S.Stair108 b a y x c l k n m T W ∧ S.Flat108 a x y d e ∧
    (S.P (mult x (d-1)+mult y (e-1)-a) → d=2 ∨ e=2 ∨ d=k ∨ e=l)

def Normal108 (a b x y c : Int) (k l : Nat) :=
  S.Short108 a b x y c k l ∨ S.Level108 a b x y c k l

theorem normalizeStairs108 (asym : S.AS) (h : S.Stairs108 a b x y c k l) :
    S.Level108 a b x y c k l ∨ S.Level108 b a y x c l k := by
  obtain ⟨d,e,m,n,R,V,T,W,f,g⟩ := h
  rcases S.oneFlat108 asym f g with u|v
  · exact .inl ⟨d,e,m,n,R,V,T,W,f,g,u,S.flatEdge108 asym f g u⟩
  exact .inr ⟨n,m,e,d,T,W,R,V,g,f,v,S.flatEdge108 asym g f v⟩

theorem normalize108 (asym : S.AS) (t : S.Rect108 a b x y c k l) :
    S.Normal108 a b x y c k l ∨ S.Normal108 b a x y c k l ∨
    S.Normal108 a b y x c l k ∨ S.Normal108 b a y x c l k := by
  by_cases ha : S.Uses (x+y) a
  · exact .inl (.inl (S.shortOfUse108 t ha))
  by_cases hb : S.Uses (x+y) b
  · exact .inr (.inl (.inl (S.shortOfUse108 (S.flipRow108 t) hb)))
  rcases S.chooseStairs108 t ha hb with r|r
  · rcases S.normalizeStairs108 asym r with u|u
    · exact .inl (.inr u)
    exact .inr (.inr (.inr (.inr u)))
  rcases S.normalizeStairs108 asym r with u|u
  · exact .inr (.inl (.inr u))
  exact .inr (.inr (.inl (.inr u)))

theorem normalRect108 (h : S.Normal108 a b x y c k l) : S.Rect108 a b x y c k l := by
  rcases h with r|⟨_,_,_,_,_,_,_,_,r,_⟩
  · exact r.1
  exact r.toRect108

theorem cover108 (asym : S.AS) (h : S.Normal108 a b x y c k l) :
    ∃ A B, A.length≤2 ∧ B.length≤3 ∧ S.Cover108 a x y k l A ∧ S.Cover108 b x y k l B := by
  rcases h with r|⟨d,e,_,_,_,_,_,_,f,g,flat,_⟩
  · obtain ⟨u,v⟩ := S.shortCover108 r
    exact ⟨_,_,by simp,by simp,u,v⟩
  obtain ⟨u,B,b0,v⟩ := S.flatCover108 asym f g flat
  exact ⟨_,B,by simp,b0,u,v⟩

def Obstruction108 :=
  ∃ a b x y c k l p, S.Normal108 a b x y c k l ∧
    S.Outer108 a b x y k l p ∧ S.Outer108 a b x y k l (S.F-p) ∧
    ∃ A B, A.length≤2 ∧ B.length≤3 ∧ S.Cover108 a x y k l A ∧ S.Cover108 b x y k l B

theorem obstruction108 (t : S.LargeAS L G) : ¬ S.NoCross ↔ S.Obstruction108 := by
  constructor
  · intro no
    have use {a b x y c k l} (h : S.Normal108 a b x y c k l) : S.Obstruction108 := by
      obtain ⟨p,r,s⟩ := S.outer108 t (S.normalRect108 h)
      exact ⟨a,b,x,y,c,k,l,p,h,r,s,S.cover108 t.asym h⟩
    apply Classical.byContradiction
    intro n
    apply no
    intro p i x j y hx hy u v d r
    apply Classical.byContradiction
    intro ne
    obtain ⟨c,k,l,w⟩ := S.rectOfCross t hx hy u v d r ne
    rcases S.normalize108 t.asym w with h|h|h|h <;> exact n (use h)
  rintro ⟨_,_,_,_,_,_,_,_,h,_⟩
  exact S.crossOfRect (S.normalRect108 h)

def Boxes108 := ∀ T : NS, ∀ l g, T.LargeAS l g → T.Visible107 l g → ¬ T.Obstruction108
def After108 := ∀ T : NS, ∀ l g, T.LargeAS l g → T.Visible107 l g →
  T.NoCross → T.Remaining107 l g

theorem tables108 : TablesCase107 ↔ Boxes108 ∧ After108 := by
  constructor
  · intro h
    exact ⟨fun T l g t v u => (T.obstruction108 t).mpr u (h T l g t v).cross,
      fun T l g t v _ => h T l g t v⟩
  rintro ⟨x,y⟩ T l g t v
  exact y T l g t v (Classical.byContradiction (fun n => x T l g t v ((T.obstruction108 t).mp n)))

theorem sufficient108 (x : Boxes108) (y : After108) (a : AlignedVisible107)
    (e : ExchangeCase) : P20.Goal := sufficientShift107 (tables108.mpr ⟨x,y⟩) a e
end
end P20.NS
