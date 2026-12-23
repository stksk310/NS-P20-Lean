module

public import P20.Rectangle.Steps.Cross111

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z : Nat}

theorem noAxis111 (f : S.Rect108 a b x y c k l)
    (hp : S.PF q) (sum : p+q=S.F) (pa : S.Uses (p+a) c)
    (w : q+c=mult x i) : False := by
  by_cases le : k≤i
  · have := f.eq
    exact f.yb.1.1 (S.via (S.add pa (S.diffMult f.hi.1 le)) (by omega))
  have nd := f.nd
  simp at nd
  have := S.shortSingle f.xcrit (show i+1<k+1 by omega) c f.hk
    (by unfold Uses;rw [nextMult];exact S.via (hp.2 _ f.hi.1 f.hi.2.1) (by omega))
  omega

theorem same111 (asym : S.AS) (f : S.Stair108 a b x y c k l d e R V)
    (g : S.Stair108 b a y x c l k n m T W)
    (fl : S.Flat108 a x y d e) (gl : S.Flat108 b y x n m)
    (sum : p+q=S.F) (hp : S.Outer108 a b x y k l p) (hq : S.PF q)
    (na : ¬ S.Uses (p+a) b) : S.Uses (p+b) a := by
  apply Classical.byContradiction
  intro nb
  have pa := S.hitC111 asym f g fl hp na
  have pc := S.hitC111 asym g f gl (S.turnOuter111 hp) nb
  obtain ⟨i,j,w⟩ := S.extractij_ f.toFrame (hq.2 _ f.hk.1 f.hk.2.1)
    (S.rev111 sum pa) (S.rev111 sum pc) (S.noLoop hq _)
  simp [word5] at w
  by_cases h : i=0
  · exact S.noAxis111 (S.flipAxis108 f.toRect108) hq sum pa (i:=j) (by simpa [h] using w)
  by_cases h0 : j=0
  · exact S.noAxis111 f.toRect108 hq sum pa (i:=i) (by simpa [h0] using w)
  exact S.crossFlat111 asym f g fl gl sum pc pa nb na w (by omega) (by omega)

def Side111 (a b c p : Int) :=
  ¬ S.Uses (p+a) b ∧ S.Uses (p+a) c ∧ S.Uses (p+b) a ∧ ¬ S.Uses (p+c) a

theorem shared111 (asym : S.AS) (f : S.Stair108 a b x y c k l d e R V)
    (g : S.Stair108 b a y x c l k n m T W)
    (fl : S.Flat108 a x y d e) (gl : S.Flat108 b y x n m)
    (sum : p+q=S.F) (hp : S.Outer108 a b x y k l p) (hq : S.Outer108 a b x y k l q)
    (na : ¬ S.Uses (p+a) b) : S.Side111 a b c p ∧ S.Side111 a b c q := by
  have u0 := S.same111 asym f g fl gl sum hp hq.1.1 na
  have nb := S.rev111 sum u0
  have v0 := S.same111 asym f g fl gl (by omega) hq hp.1.1 nb
  have pa := S.hitC111 asym f g fl hp na
  have qa := S.hitC111 asym f g fl hq nb
  exact ⟨⟨na,pa,u0,S.rev111 (by omega) qa⟩,nb,qa,v0,S.rev111 sum pa⟩

def SharedCase111 := ∀ S : NS, ∀ L G, S.LargeAS L G → S.Visible107 L G →
  ∀ a b x y c k l d e n m R V T W p q,
    S.Stair108 a b x y c k l d e R V → S.Stair108 b a y x c l k n m T W →
    S.Flat108 a x y d e → S.Flat108 b y x n m → p+q=S.F →
    S.Outer108 a b x y k l p → S.Outer108 a b x y k l q →
    S.Side111 a b c p → S.Side111 a b c q → False

theorem sharedEquiv111 : SharedCase111 ↔ FlatCase111 := by
  constructor
  · intro u S L G big vis a b x y c k l d e n m R V T W f g fl gl
    obtain ⟨p,hp,hq⟩ := S.outer108 big f.toRect108
    by_cases h : S.Uses (p+a) b
    · have np := S.turnOuter111 hp
      have nq := S.turnOuter111 hq
      obtain ⟨sq,sp⟩ := S.shared111 big.asym g f gl fl (by omega) nq np
        (S.rev111 (by omega) h)
      exact u S L G big vis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g f gl fl (by omega) nq np sq sp
    obtain ⟨sp,sq⟩ := S.shared111 big.asym f g fl gl (by omega) hp hq h
    exact u S L G big vis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g fl gl (by omega) hp hq sp sq
  intro u S L G big vis a b x y c k l d e n m R V T W p q f g fl gl _ _ _ _ _
  exact u S L G big vis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g fl gl

theorem final111 (h : SharedCase111) (y0 : After108)
    (a0 : AlignedVisible107) (e0 : ExchangeCase) : P20.Goal :=
  conclude111 (sharedEquiv111.mp h) y0 a0 e0

end P20.NS
