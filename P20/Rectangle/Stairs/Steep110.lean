module

public import P20.Rectangle.Stairs.AxisCut110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}
variable {R V T W r s H t B D Z U : Nat}

theorem narrow110 (f : S.Rect108 a b x y c k l)
    (cov : S.Cover108 a x y k l [(1,l),(k,1),(i,j)])
    (p0 : Point108 a x y i j r v c) (p1 : Point108 a x y I J s h c)
    (ix : I<k) (jy : J<l) (vh : v+v<h) (pure : S.Single (mult c h) c)
    (hi : 1<i) (hj : 1<j) (cap : I≤i+2) : False := by
  have above {m n u t} (p : Point108 a x y m n u t c) (le : m<k) (lt : n<l) :
      i≤m ∧ j≤n := by
    obtain ⟨h0,h1,q0⟩ := S.touch110 f p (by omega) (by omega)
    have := (cov m n h0 h1 (by omega) (by omega)).mp q0
    simp at this
    omega
  have pos := above p1 ix jy
  have d0 := (S.peel110 f p0 p1 pos.1 pos.2 (by omega) pure).2
  have pos' := above d0 (by omega) (by omega)
  have d1 := (S.peel110 f p0 d0 pos'.1 pos'.2 (by omega)
    (S.belowSingle (S.diffMult f.hk.1 (by omega)) pure)).2
  have := above d1 (by omega) (by omega)
  omega

theorem steep110 (f : S.Stair108 a b x y c k l d e R V)
    (g : S.Stair108 b a y x c l k l k T W)
    (p0 : Point108 a x y d 1 r v c)
    (p1 : Point108 b x y i j s h c)
    (ix : i+d=k+1)
    (rr : r<R) (st : s<T) (hh : v+h<H) (hc : S.Single (mult c H) c) :
    j<e := by
  apply Nat.lt_of_not_ge
  intro ge
  have nd := f.nd
  simp at nd
  have base := g.low
  have low := f.low
  have ax := S.usesDiff f.ha (show r+1<R+1 by omega)
  have bx := S.diffMult f.hx.1 (show s+1≤T+1 by omega)
  have yc := S.diffMult f.hj.1 ge
  have cc := S.diffMult f.hk.1 (Nat.le_of_lt hh)
  have se : mult x i+mult x d=mult x k+x := by rw [←mult_split,ix,nextMult]
  unfold Point108 at p0 p1 base low
  unfold Uses at ax
  rw [mult_split] at cc
  simp only [nextMult,zeroMult] at p0 p1 base low ax bx
  have := hc a f.ha (S.via (S.add (S.add ax bx) (S.add yc
    (S.add cc (S.add (S.mult_mem f.hk.1 V) (S.mult_mem f.hk.1 W))))) (by omega))
  omega

end P20.NS
