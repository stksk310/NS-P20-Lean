module

public import P20.Rectangle.Complement.Align112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

structure Edge112 (a b x y c p q : Int) (k l e n R V T W r v w : Nat) : Prop
    extends S.Duo112 a b x y c p q k l k e n k R V T W where
  pos : e+n=l+1 ∨ (e+n=l+2 ∧ k=2 ∧ n<e)
  pc : p+c=mult x (k-1)+mult y (min e n-1)
  high : Point108 a x y k 1 r v c
  top : Point108 b y x n 1 0 w c
  rv : r<R ∧ V<v
  ww : W<w

theorem makeEdge112 (D : S.Duo112 a b x y c p q k l k e n k R V T W)
    (pos : e+n=l+1 ∨ (e+n=l+2 ∧ k=2 ∧ n<e)) (no : ¬ S.Uses (p+c) b) :
    ∃ r v w, S.Edge112 a b x y c p q k l e n R V T W r v w := by
  have f := D.f
  have g := D.g
  have pc := S.corner112 D no
  rw [show min k k=k by omega] at pc
  obtain ⟨r,v,u0,h0,h1,_⟩ := S.stairHigh108 f
  obtain ⟨t,w,b0,_,w0,_⟩ := S.stairHigh108 g
  have := f.eq
  have := D.sum
  have := g.wide
  have := f.wide
  have := f.tall
  have t0 : t=0 := by
    by_cases z0 : 0<t
    · have use := S.usesDiff f.hx z0
      have dx := predMult x (show 0<k by omega)
      have dy := S.diffMult f.hj.1 (show min e n-1+n≤l by omega)
      simp only [Point108,Uses,nextMult,mult_split,zeroMult] at use b0 dy
      exact (D.sq.1.1 (S.via (S.add (S.add dy use)
        (S.add (S.mult_mem f.hk.1 w) f.hk.1)) (by omega))).elim
    omega
  subst t
  exact ⟨r,v,w,D,pos,pc,u0,b0,⟨h0,h1⟩,w0⟩

theorem left112 (E : S.Edge112 a b x y c p q k l e n R V T W r v w) :
    p+x=mult y (min e n-2)+mult a (r+1)+mult c (v-1) := by
  have := E.f.tall
  have := E.g.wide
  have := E.f.wide
  have := E.rv
  have pc := E.pc
  have eq := E.high
  have dx := predMult x (show 0<k by omega)
  have dy := predMult y (show 0<min e n-1 by omega)
  rw [show min e n-1-1=min e n-2 by omega] at dy
  have dc := predMult c (show 0<v by omega)
  simp only [Point108,nextMult,zeroMult] at eq ⊢
  omega

theorem right112 (E : S.Edge112 a b x y c p q k l e n R V T W r v w)
    (le : n≤e) : p+y=mult x (k-2)+b+mult c (w-1) := by
  have := E.g.wide
  have := E.f.wide
  have := E.ww
  have pc := E.pc
  rw [show min e n=n by omega] at pc
  have eq := E.top
  have dx := predMult x (show 0<k-1 by omega)
  rw [show k-1-1=k-2 by omega] at dx
  have dy := predMult y (show 0<n by omega)
  have dc := predMult c (show 0<w by omega)
  simp only [Point108,nextMult,zeroMult] at eq
  omega

end P20.NS
