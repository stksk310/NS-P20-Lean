module

public import P20.Rectangle.Steps.Height111

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z : Nat}

theorem both111 (g : S.Stair108 b a y x c l k n m T W)
    (cov : S.Cover108 b x y k l [(1,l),(k,1),(i,j)])
    (ij : i=1 ∨ j=1) (hi : 1≤i) (hj : 1≤j) (ik : i<k) (jl : j<l) :
    S.Flat108 b y x n m ∧ ((i=1 ∧ m=k ∧ n=j) ∨ (j=1 ∧ n=l ∧ m=i)) := by
  have hm := S.endRange108 (S.flipAxis108 g.toRect108) g.ey
  have hn := S.endRange108 g.toRect108 g.dx
  have := g.tall
  have := g.wide
  have x0 : S.Touch108 b x y m 1 := by simpa [Touch108] using g.ey.1
  have y0 : S.Touch108 b x y 1 n := by simpa [Touch108,Int.add_comm] using g.dx.1
  have dx := (cov m 1 hm.1 (by omega) hm.2 (by omega)).mp x0
  have dy := (cov 1 n (by omega) hn.1 (by omega) hn.2).mp y0
  have ne : ¬ S.Touch108 b x y (m-1) 1 :=
    fun h => g.ey.2 (m-1) (by omega) (by simpa [Touch108] using h)
  have nz : ¬ S.Touch108 b x y 1 (n-1) :=
    fun h => g.dx.2 (n-1) (by omega) (by simpa [Touch108,Int.add_comm] using h)
  rw [cov (m-1) 1 (by omega) (by omega) (by omega) (by omega)] at ne
  rw [cov 1 (n-1) (by omega) (by omega) (by omega) (by omega)] at nz
  simp at dx dy ne nz
  refine ⟨?_,by omega⟩
  intro u0
  have := (cov _ _ (by omega) (by omega) (by omega) (by omega)).mp (S.swapTouch108 u0)
  simp at this
  omega

def BothCase111 := ∀ S : NS, ∀ L G, S.LargeAS L G → S.Visible107 L G →
  ∀ a b x y c k l e n R V T W,
    S.Stair108 a b x y c k l k e R V → S.Stair108 b a y x c l k n k T W →
    S.Flat108 a x y k e → S.Flat108 b y x n k → e+n=l+1 → False

def LowCase111 := ∀ S : NS, ∀ L G, S.LargeAS L G → S.Visible107 L G →
  ∀ a b x y c k l d m R V T W,
    S.Stair108 a b x y c k l d 2 R V → S.Stair108 b a y x c l k l m T W →
    S.Flat108 a x y d 2 → S.P (mult x (d-1)+mult y (2-1)-a) → False

theorem route111 (both : BothCase111) (low : LowCase111) : EdgeCase110 := by
  intro S L G big vis a b x y c k l p _ _ d e m n R V T W i j f g flat ix jy _ w
  have := f.tall
  have := f.wide
  have hd := (S.endRange108 f.toRect108 f.dx).2
  have he := (S.endRange108 (S.flipAxis108 f.toRect108) f.ey).2
  rcases w with ⟨_,ij,_,cov⟩|⟨eq,eq',nj,z0,⟨v,high,top⟩,cov⟩
  · obtain ⟨u0,w0⟩ := S.both111 g cov ij (by omega) (by omega) (by omega) (by omega)
    rcases w0 with ⟨i0,m0,n0⟩|⟨j0,n0,m0⟩
    · have := show d=k by omega
      subst d m
      exact both S L G big vis _ _ _ _ _ _ _ _ _ _ _ _ _ f g flat u0 (by omega)
    have := show e=l by omega
    subst e n
    exact both S L G big vis _ _ _ _ _ _ _ _ _ _ _ _ _ g f u0 flat (by omega)
  by_cases t : e=2
  · have nl := show n=l by omega
    subst e
    rw [nl] at g
    exact low S L G big vis _ _ _ _ _ _ _ _ _ _ _ _ _ f g flat (eq.symm ▸ f.yb)
  have := show d=k by omega
  subst d
  have := show i=1 by omega
  subst i
  obtain ⟨m0,fl⟩ := S.height111 big.asym f g flat cov nj jy high top (by omega)
  subst m
  apply low S L G big vis _ _ _ _ _ _ _ _ _ _ _ _ _ g f fl
  rw [show n-1=j by omega,Int.add_comm,eq']
  exact f.xa

theorem finish111 (both : BothCase111) (low : LowCase111) (y0 : After108)
    (a0 : AlignedVisible107) (e0 : ExchangeCase) : P20.Goal :=
  finish110 (route111 both low) y0 a0 e0

end P20.NS
