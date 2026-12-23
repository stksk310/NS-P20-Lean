module

public import P20.Rectangle.Steps.Inside111

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z : Nat}

theorem noRise111 {L G} (big : S.LargeAS L G)
    (t : S.Rise111 a b x y c k l d 2 i j R V T W v)
    (hk : i+1<k) (hj : 1<j) : False := by
  obtain ⟨cap,_,hp⟩ := S.maxY111 big.asym t hk hj
  let p := mult y 2+mult c (W+1)-a
  have hq : S.PF (S.F-p) := by
    apply big.asym
    · exact fun u0 => S.gapY111 t (n:=2) (z:=W+1) (by omega) (by omega)
        (S.via u0 (by unfold p;omega))
    intro w
    exact hp.1 (S.via w (by unfold p;omega))
  obtain ⟨l0,_,box⟩ := S.box111 (p:=p) (q:=S.F-p)
    ⟨t,cap,hp,hq,by omega,by unfold p;omega⟩ hk hj
  exact S.noBox111 big box

theorem lowFlat111 {L G} (big : S.LargeAS L G)
    (f : S.Stair108 a b x y c k l d 2 R V)
    (g : S.Stair108 b a y x c l k l m T W)
    (flat : S.Flat108 a x y d 2)
    (hp : S.P (mult x (d-1)+mult y (2-1)-a)) :
    (d=2 ∨ l=2) ∧ S.Flat108 b y x l m := by
  have hd := (S.endRange108 f.toRect108 f.dx).2
  have hm := (S.endRange108 (S.flipAxis108 g.toRect108) g.ey).2
  have := f.wide
  have := g.wide
  have := g.tall
  have use : S.Touch108 b x y m 1 := by simpa [Touch108] using g.ey.1
  rw [S.threshold108 big.asym f flat (by omega) (by omega) hm (by omega)] at use
  have end0 : ¬ S.Touch108 b x y (m-1) 1 := fun u0 =>
    g.ey.2 (m-1) (by omega) (by simpa [Touch108] using u0)
  rw [S.threshold108 big.asym f flat (by omega) (by omega) (by omega) (by omega)] at end0
  simp only [hp,not_true_eq_false,or_false] at use end0
  suffices h : d=2 ∨ l=2 by
    refine ⟨h,?_⟩
    intro u0
    have u1 := S.swapTouch108 u0
    rw [S.threshold108 big.asym f flat (by omega) (by omega) (by omega) (by omega)] at u1
    simp only [hp,not_true_eq_false,or_false] at u1
    omega
  by_cases h : d=2 ∨ l=2
  · exact h
  have := show m=k by omega
  subst m
  obtain ⟨_,_,_,_,v,high,top⟩ := S.eta108 big.asym f g hp
  have cov : S.Cover108 b x y k l [(k,1),(1,l-1+1),(k+1-d+1,l-1)] := by
    intro u n hu hn h1 h2
    rw [S.threshold108 big.asym f flat hu hn h1 h2]
    simp only [hp,not_true_eq_false,or_false]
    simp [hu,hn]
    omega
  have g' : S.Stair108 b a y x c l k (l-1+1) k T W := by
    rwa [show l-1+1=l by omega]
  have t' : Point108 b y x (l-1+1) 1 0 v c := by rwa [show l-1+1=l by omega]
  exact (S.noRise111 big (i:=k+1-d) (j:=l-1) (v:=v)
    ⟨f,g',flat,cov,by omega,by omega,high,t'⟩ (by omega) (by omega)).elim

def FlatCase111 := ∀ S : NS, ∀ L G, S.LargeAS L G → S.Visible107 L G →
  ∀ a b x y c k l d e n m R V T W,
    S.Stair108 a b x y c k l d e R V → S.Stair108 b a y x c l k n m T W →
    S.Flat108 a x y d e → S.Flat108 b y x n m → False

theorem flatEquiv111 : FlatCase111 ↔ EdgeCase110 := by
  constructor
  · intro h
    apply route111
    · intro S L G big vis a b x y c k l e n R V T W f g flat fl _
      exact h S L G big vis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g flat fl
    intro S L G big vis a b x y c k l d m R V T W f g flat hp
    exact h S L G big vis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g flat
      (S.lowFlat111 big f g flat hp).2
  intro h S L G big vis a b x y c k l d e n m R V T W f g flat _
  have pat := patterns110.mpr (edges110.mp h)
  rcases S.normalize108 big.asym f.toRect108 with u|u|u|u
  all_goals
    have close : ∀ a b x y c k l, S.Normal108 a b x y c k l → False := by
      intro a b x y c k l w
      obtain ⟨r,hr,hs⟩ := S.outer108 big (S.normalRect108 w)
      exact pat S L G big vis a b x y c k l r (S.pattern108 big.asym w) hr hs
    exact close _ _ _ _ _ _ _ u

theorem conclude111 (h : FlatCase111) (y0 : After108)
    (a0 : AlignedVisible107) (e0 : ExchangeCase) : P20.Goal :=
  finish110 (flatEquiv111.mp h) y0 a0 e0

end P20.NS
