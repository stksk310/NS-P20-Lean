module

public import P20.Rectangle.Stairs.Roof110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}
variable {R V T W r s H t B D Z U : Nat}

theorem edgeOnly110 (asym : S.AS) (f : S.Stair108 a b x y c k l d e R V)
    (g : S.Stair108 b a y x c l k n m T W)
    (flat : S.Flat108 a x y d e)
    (cov : S.Cover108 b x y k l [(1,l),(k,1),(i,j)])
    (ix : i+d=k+1) (jy : j+e=l+1) (cond : i=1 ∨ j=1 ∨ i<d) : i=1 ∨ j=1 := by
  apply Classical.byContradiction
  intro no
  have hd := (S.endRange108 f.toRect108 f.dx).2
  have he := (S.endRange108 (S.flipAxis108 f.toRect108) f.ey).2
  have hm := S.endRange108 (S.flipAxis108 g.toRect108) g.ey
  have hn := S.endRange108 g.toRect108 g.dx
  have := f.wide
  have := f.tall
  have h : S.Touch108 b x y m 1 := by simpa [Touch108] using g.ey.1
  have u : S.Touch108 b x y 1 n := by simpa [Touch108,Int.add_comm] using g.dx.1
  have m0 := (cov m 1 (by omega) (by omega) (by omega) (by omega)).mp h
  have n0 := (cov 1 n (by omega) (by omega) (by omega) (by omega)).mp u
  simp at m0 n0
  have := show m=k by omega
  have := show n=l by omega
  subst m n
  have tip : S.Tip108 b x y i j := by
    apply S.forcedTip108 f.hi f.hj
    · rw [cov i j (by omega) (by omega) (by omega) (by omega)]
      simp
    · rw [cov (i-1) j (by omega) (by omega) (by omega) (by omega)]
      simp;omega
    rw [cov i (j-1) (by omega) (by omega) (by omega) (by omega)]
    simp;omega
  obtain ⟨s,h0,p0⟩ := S.tipWord108 (S.flipRow108 f.toRect108) tip (by omega) (by omega)
  exact S.noDeep110 asym f g flat cov p0 ix jy (by omega) (by omega) (by omega)

def EdgeCase110 := ∀ T : NS, ∀ L G, T.LargeAS L G → T.Visible107 L G →
  ∀ a b x y c k l p, T.Outer108 a b x y k l p → T.Outer108 a b x y k l (T.F-p) →
  ∀ d e m n R V U W i j, T.Stair108 a b x y c k l d e R V →
    T.Stair108 b a y x c l k n m U W → T.Flat108 a x y d e → i+d=k+1 → j+e=l+1 →
    T.Cover108 a x y k l [(1,e),(d,1)] →
    ((¬T.P (mult x (d-1)+mult y (e-1)-a) ∧ (i=1 ∨ j=1) ∧ ¬(i=1 ∧ j=1) ∧
      T.Cover108 b x y k l [(1,l),(k,1),(i,j)]) ∨
     (mult x (d-1)+mult y (e-1)-a=mult y l-b ∧ mult x i+mult y j-b=mult x k-a ∧
      n=j+1 ∧ (d=k ∨ e=2) ∧ (∃ v, Point108 a x y d 1 0 v c ∧ Point108 b y x n 1 0 v c) ∧
      T.Cover108 b x y k l [(k,1),(1,j+1),(i+1,j)])) → False

theorem edges110 : EdgeCase110 ↔ StairCase109 := by
  constructor
  · rintro u T L G big vis a b x y c k l p pat no hp hq
    rcases pat with sh|⟨d,e,m,n,R,V,U,W,i,j,f,g,flat,ix,jy,ca,z⟩
    · exact no sh.1
    apply u T L G big vis a b x y c k l p hp hq d e m n R V U W i j f g flat ix jy ca
    rcases z with ⟨h,s,w,cov⟩|v
    · exact .inl ⟨h,T.edgeOnly110 big.asym f g flat cov ix jy s,w,cov⟩
    exact .inr v
  intro u T L G big vis a b x y c k l p hp hq d e m n R V U W i j f g flat ix jy ca z
  apply u T L G big vis a b x y c k l p _ (T.shortClosed110 big vis) hp hq
  refine .inr ⟨d,e,m,n,R,V,U,W,i,j,f,g,flat,ix,jy,ca,?_⟩
  rcases z with ⟨h,s,w,cov⟩|v
  · exact .inl ⟨h,by omega,w,cov⟩
  exact .inr v

theorem finish110 (s0 : EdgeCase110) (y0 : After108)
    (a0 : AlignedVisible107) (e0 : ExchangeCase) : P20.Goal :=
  conclude110 (edges110.mp s0) y0 a0 e0

end P20.NS
