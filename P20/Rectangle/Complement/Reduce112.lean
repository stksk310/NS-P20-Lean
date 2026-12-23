module

public import P20.Rectangle.Complement.End112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem smallD112 {L G} (big : S.LargeAS L G)
    (D : S.Duo112 a b x y c p q k l d e n m R V T W) :
    d<k ∧ n=l ∧ S.Uses (p+c) b ∧ S.Uses (q+c) b := by
  have f := D.f
  have g := D.g
  have hd := (S.endRange108 f.toRect108 f.dx).2
  have hn := (S.endRange108 g.toRect108 g.dx).2
  have diag := S.diagonal108 f.toRect108 f.dx g.dx
  have alt := S.diagonal108 (S.flipAxis108 f.toRect108) f.ey g.ey
  have := S.order112 big D
  by_cases eq : d=k
  · subst d
    have : m=k := by omega
    subst m
    obtain ⟨r,v,high,ha,_⟩ := S.stairHigh108 f
    obtain ⟨t,w,top,hb,_⟩ := S.stairHigh108 g
    exact (S.forkClosed112 big (show S.Fork112 a b x y c p q k l e n R V T W r v t w from
      ⟨D,by omega,high,top,S.colors112 D.toDouble112 high top,hb,ha⟩)).elim
  exact ⟨by omega,by omega,Classical.byContradiction fun h0 =>
    eq (S.align112 D h0).1,Classical.byContradiction fun h0 =>
    eq (S.align112 (S.mirror112 D) h0).1⟩

def Narrow112 := ∀ S : NS, ∀ L G, S.LargeAS L G → S.Visible107 L G →
  ∀ a b x y c k l d e m R V T W p q,
    S.Duo112 a b x y c p q k l d e l m R V T W →
    d<k → S.Uses (p+c) b → S.Uses (q+c) b → False

theorem narrowEquiv112 : Narrow112 ↔ WholeCase111 := by
  constructor
  · intro u S L G big vis a b x y c k l d e n m R V T W p q f g fl gl sum hp hq sp sq
    have D : S.Duo112 a b x y c p q k l d e n m R V T W :=
      ⟨⟨big.asym,f,g,fl,gl⟩,sum,hp,hq,sp,sq⟩
    obtain ⟨dk,nl,pc,qc⟩ := S.smallD112 big D
    subst n
    exact u S L G big vis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D dk pc qc
  intro u S L G big vis a b x y c k l d e m R V T W p q D _ _ _
  exact u S L G big vis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D.f D.g D.fl D.gl
    D.sum D.hp D.hq D.sp D.sq

theorem complete112 (h : Narrow112) (y0 : After108)
    (a0 : AlignedVisible107) (e0 : ExchangeCase) : P20.Goal :=
  complete111 (narrowEquiv112.mp h) y0 a0 e0

end P20.NS
