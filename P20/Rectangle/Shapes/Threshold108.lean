module

public import P20.Rectangle.Shapes.Reduce108

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c : Int} {k l i j I J d e R V : Nat}

theorem touchUp108 (hx : S.Atom x) (hy : S.Atom y) (w : S.Touch108 a x y i j)
    (h : i≤I) (g : j≤J) : S.Touch108 a x y I J := by
  unfold Touch108 at *
  exact S.via (S.add w (S.add (S.diffMult hx.1 h) (S.diffMult hy.1 g))) (by omega)

def Flat108 (a x y : Int) (d e : Nat) := ¬ S.Touch108 a x y (d-1) (e-1)

theorem flatIff108 (t : S.Stair108 a b x y c k l d e R V)
    (flat : S.Flat108 a x y d e) (hi : 1≤i) (hj : 1≤j) :
    S.Touch108 a x y i j ↔ d≤i ∨ e≤j := by
  constructor
  · intro u
    exact Classical.byContradiction (fun q => flat
      (S.touchUp108 t.hi t.hj u (by omega) (by omega)))
  rintro (h|h)
  · exact S.touchUp108 t.hi t.hj (i:=d) (j:=1) (by simpa [Touch108] using t.dx.1) h hj
  exact S.touchUp108 t.hi t.hj (i:=1) (j:=e)
    (by simpa [Touch108,Int.add_comm] using t.ey.1) hi h

theorem inner108 (asym : S.AS) (t : S.Stair108 a b x y c k l d e R V)
    (flat : S.Flat108 a x y d e) (h : i+I=k) (g : j+J=l)
    (hi : 1≤i) (hj : 1≤j) :
    S.Touch108 b x y I J ↔ i<d ∧ j<e ∧
      (i+1≠d ∨ j+1≠e ∨ ¬ S.P (mult x i+mult y j-a)) := by
  constructor
  · intro w
    have no : ¬ S.Touch108 a x y i j :=
      fun r => S.rectAvoid108 t.toRect108 r w (by omega) (by omega)
    have b0 := mt (S.flatIff108 t flat hi hj).mpr no
    have gap : ¬ S.P (mult x i+mult y j-a) := by
      intro hp
      have eq := t.eq
      rw [← h,← g,mult_split,mult_split] at eq
      unfold Touch108 at w
      exact (S.reflect asym hp).1.1 (S.via w (by omega))
    exact ⟨by omega,by omega,.inr (.inr gap)⟩
  rintro ⟨p,q,r⟩
  rcases S.rectPair108 asym t.toRect108 h g with u|u|⟨u,_⟩
  · have := (S.flatIff108 t flat hi hj).mp u
    omega
  · exact u
  have f : S.Touch108 a x y (i+1) j := by
    unfold Touch108
    rw [nextMult]
    exact S.via (u.1.2 _ t.hi.1 t.hi.2.1) (by omega)
  have z : S.Touch108 a x y i (j+1) := by
    unfold Touch108
    rw [nextMult]
    exact S.via (u.1.2 _ t.hj.1 t.hj.2.1) (by omega)
  have := (S.flatIff108 t flat (by omega) hj).mp f
  have := (S.flatIff108 t flat hi (by omega)).mp z
  rcases r with h|h|h
  · omega
  · omega
  exact (h u).elim

theorem threshold108 (asym : S.AS) (t : S.Stair108 a b x y c k l d e R V)
    (flat : S.Flat108 a x y d e) (hi : 1≤I) (hj : 1≤J) (h : I≤k) (g : J≤l) :
    S.Touch108 b x y I J ↔ I=k ∨ J=l ∨
      (k<I+d ∧ l<J+e ∧ (I+d≠k+1 ∨ J+e≠l+1 ∨
        ¬ S.P (mult x (d-1)+mult y (e-1)-a))) := by
  by_cases eq : I=k
  · have f : S.Touch108 b x y k 1 := by
      simp only [Touch108,nextMult,zeroMult]
      exact S.via (t.xb.1.2 _ t.hj.1 t.hj.2.1) (by omega)
    exact iff_of_true (S.touchUp108 t.hi t.hj f (by omega) hj) (.inl eq)
  by_cases eq' : J=l
  · have f : S.Touch108 b x y 1 l := by
      simp only [Touch108,nextMult,zeroMult]
      exact S.via (t.yb.1.2 _ t.hi.1 t.hi.2.1) (by omega)
    exact iff_of_true (S.touchUp108 t.hi t.hj f hi (by omega)) (.inr (.inl eq'))
  rw [S.inner108 asym t flat (i:=k-I) (j:=l-J) (by omega) (by omega) (by omega) (by omega)]
  by_cases b0 : I+d=k+1 ∧ J+e=l+1
  · rw [show k-I=d-1 by omega,show l-J=e-1 by omega]
    simp [eq,eq',b0.1,b0.2,Nat.sub_add_cancel (show 1≤d by omega),Nat.sub_add_cancel (show 1≤e by omega),show d-1<d by omega,show e-1<e by omega]
  omega
end P20.NS
