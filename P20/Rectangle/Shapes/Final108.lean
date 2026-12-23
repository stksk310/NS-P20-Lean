module

public import P20.Rectangle.Shapes.Eta108

@[expose] public section

namespace P20.NS
noncomputable section
variable (S : NS) {a b x y c : Int} {k l d e m n R V T W i j : Nat}

theorem central108 (asym : S.AS)
    (f : S.Stair108 a b x y c k l d e R V)
    (z : S.Stair108 b a y x c l k n m T W)
    (flat : S.Flat108 a x y d e)
    (ix : i+d=k+1) (jy : j+e=l+1)
    (no : ¬ S.P (mult x (d-1)+mult y (e-1)-a)) :
    (i=1 ∨ j=1 ∨ i<d) ∧ ¬(i=1 ∧ j=1) := by
  have hd := (S.endRange108 f.toRect108 f.dx).2
  have he := (S.endRange108 (S.flipAxis108 f.toRect108) f.ey).2
  have dd := f.wide
  have ee := f.tall
  have u : S.Touch108 b x y i j :=
    (S.threshold108 asym f flat (by omega) (by omega) (by omega) (by omega)).mpr
      (.inr (.inr ⟨by omega,by omega,.inr (.inr no)⟩))
  have nz : ¬(i=1 ∧ j=1) := by
    rintro ⟨rfl,rfl⟩
    exact z.ey.2 1 z.tall (by simpa [Touch108] using u)
  refine ⟨?_,nz⟩
  by_cases b0 : i=1 ∨ j=1
  · omega
  have mx := S.diagonal108 (S.flipAxis108 f.toRect108) f.ey z.ey
  have tip : S.Tip108 b x y i j := by
    apply S.forcedTip108 f.hi f.hj u
    · rw [S.threshold108 asym f flat (by omega) (by omega) (by omega) (by omega)]
      simp [no];omega
    rw [S.threshold108 asym f flat (by omega) (by omega) (by omega) (by omega)]
    simp [no];omega
  obtain ⟨r,v,p,_⟩ := S.stairHigh108 f
  obtain ⟨s,w,q⟩ := S.tipWord108 (S.flipRow108 f.toRect108) tip (by omega) (by omega)
  have := (S.stairCompare108 f z p q hd dd ee (by omega) (by omega) (by omega)).2.2
  omega

def Pattern108 (a b x y c : Int) (k l : Nat) :=
  (S.Short108 a b x y c k l ∧ S.Cover108 a x y k l [(1,1)] ∧
    S.Cover108 b x y k l [(k,1),(1,l)]) ∨
  ∃ d e m n R V T W i j, S.Stair108 a b x y c k l d e R V ∧
    S.Stair108 b a y x c l k n m T W ∧ S.Flat108 a x y d e ∧ i+d=k+1 ∧ j+e=l+1 ∧
    S.Cover108 a x y k l [(1,e),(d,1)] ∧
    ((¬S.P (mult x (d-1)+mult y (e-1)-a) ∧ (i=1 ∨ j=1 ∨ i<d) ∧ ¬(i=1 ∧ j=1) ∧
      S.Cover108 b x y k l [(1,l),(k,1),(i,j)]) ∨
     (mult x (d-1)+mult y (e-1)-a=mult y l-b ∧ mult x i+mult y j-b=mult x k-a ∧
      n=j+1 ∧ (d=k ∨ e=2) ∧ (∃ v, Point108 a x y d 1 0 v c ∧ Point108 b y x n 1 0 v c) ∧
      S.Cover108 b x y k l [(k,1),(1,j+1),(i+1,j)]))

theorem pattern108 (asym : S.AS) (h : S.Normal108 a b x y c k l) :
    S.Pattern108 a b x y c k l := by
  rcases h with u|⟨d,e,m,n,R,V,T,W,f,z,flat,_⟩
  · exact .inl ⟨u,S.shortCover108 u⟩
  have hd := (S.endRange108 f.toRect108 f.dx).2
  have he := (S.endRange108 (S.flipAxis108 f.toRect108) f.ey).2
  have := f.wide
  have := f.tall
  refine .inr ⟨d,e,m,n,R,V,T,W,k+1-d,l+1-e,f,z,flat,by omega,by omega,
    (S.flatCover108 asym f z flat).1,?_⟩
  by_cases hp : S.P (mult x (d-1)+mult y (e-1)-a)
  · obtain ⟨s,t,u,v,w⟩ := S.eta108 asym f z hp
    refine .inr ⟨s,t,by omega,v,w,?_⟩
    intro i j hi hj h0 h1
    rw [S.threshold108 asym f flat hi hj h0 h1]
    simp [hp,hi,hj]
    omega
  have p := S.central108 asym f z flat (i:=k+1-d) (j:=l+1-e) (by omega) (by omega) hp
  refine .inl ⟨hp,p.1,p.2,?_⟩
  intro i j hi hj h0 h1
  rw [S.threshold108 asym f flat hi hj h0 h1]
  simp [hp,hi,hj]
  omega

def PatternsCase108 := ∀ T : NS, ∀ L G, T.LargeAS L G → T.Visible107 L G →
  ∀ a b x y c k l p, T.Pattern108 a b x y c k l →
    T.Outer108 a b x y k l p → T.Outer108 a b x y k l (T.F-p) → False

theorem patternEquiv108 : PatternsCase108 ↔ Boxes108 := by
  constructor
  · rintro h T L G t v ⟨a,b,x,y,c,k,l,p,w,o,u,_⟩
    exact h T L G t v a b x y c k l p (T.pattern108 t.asym w) o u
  intro h T L G t v a b x y c k l p w _ _
  apply h T L G t v
  apply (T.obstruction108 t).mp
  rcases w with ⟨s,_⟩|⟨_,_,_,_,_,_,_,_,_,_,f,_⟩
  · exact T.crossOfRect s.1
  exact T.crossOfRect f.toRect108

theorem final108 (p : PatternsCase108) (y : After108) (a : AlignedVisible107)
    (e : ExchangeCase) : P20.Goal := sufficient108 (patternEquiv108.mp p) y a e
end
end P20.NS
