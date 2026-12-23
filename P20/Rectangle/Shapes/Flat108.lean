module

public import P20.Rectangle.Shapes.Four108

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c : Int} {k l d e m n R V T W i j : Nat}

theorem forcedTip108 (hx : S.Atom x) (hy : S.Atom y) (h : S.Touch108 a x y i j)
    (no : ¬ S.Touch108 a x y (i-1) j) (nb : ¬ S.Touch108 a x y i (j-1)) :
    S.Tip108 a x y i j := by
  refine ⟨h,?_⟩
  intro u v hu hv p
  have x0 : ¬u<i := fun g => no (S.touchUp108 hx hy p (by omega) hv)
  have y0 : ¬v<j := fun g => nb (S.touchUp108 hx hy p hu (by omega))
  omega

theorem flatFour108 (asym : S.AS)
    (f : S.Stair108 a b x y c k l d e R V)
    (g : S.Stair108 b a y x c l k n m T W)
    (flat : S.Flat108 a x y d e) (hp : S.P (mult x (d-1)+mult y (e-1)-a))
    (ex : i+d=k+1) (ey : j+e=l+1)
    (hi : 1<i) (hj : 1<j) (ik : i+1<k) (jl : j+1<l) : False := by
  have dd := S.diagonal108 f.toRect108 f.dx g.dx
  have ee := S.diagonal108 (S.flipAxis108 f.toRect108) f.ey g.ey
  have n0 : n=l := by omega
  have m0 : m=k := by omega
  subst n
  subst m
  have table (u v : Nat) (h : 1≤u) (q : 1≤v) (b0 : u<k) (b1 : v<l) :
      S.Touch108 b x y u v ↔ i≤u ∧ j≤v ∧ (u≠i ∨ v≠j) := by
    rw [S.threshold108 asym f flat h q (by omega) (by omega)]
    simp [hp,show u≠k by omega,show v≠l by omega]
    omega
  have corner : ¬ S.Touch108 b x y i j := by
    rw [table i j (by omega) (by omega) (by omega) (by omega)]
    omega
  have p : S.Tip108 b x y (i+1) j := by
    apply S.forcedTip108 f.hi f.hj
    · rw [table _ _ (by omega) (by omega) (by omega) (by omega)]
      omega
    · exact corner
    · rw [table _ _ (by omega) (by omega) (by omega) (by omega)]
      omega
  have q : S.Tip108 b x y i (j+1) := by
    apply S.forcedTip108 f.hi f.hj
    · rw [table _ _ (by omega) (by omega) (by omega) (by omega)]
      omega
    · rw [table _ _ (by omega) (by omega) (by omega) (by omega)]
      omega
    · exact corner
  have t := S.flipRow108 f.toRect108
  obtain ⟨s,w,u⟩ := S.tipWord108 t p (by omega) (by omega)
  obtain ⟨r,z,v⟩ := S.tipWord108 t q (by omega) (by omega)
  obtain ⟨r0,v0,h⟩ := S.endWord108 f.toRect108 f.dx
  obtain ⟨s0,w0,b0⟩ := S.endWord108 g.toRect108 g.dx
  have w1 := S.fourSigns108 f g h u v (pointRev108 b0) hi hj ik jl ex ey
  exact S.fourArithmetic108 f.toRect108 h f.low u v (pointRev108 b0)
    (pointRev108 g.low) hj jl ex ey w1

theorem flatEdge108 (asym : S.AS)
    (f : S.Stair108 a b x y c k l d e R V)
    (g : S.Stair108 b a y x c l k n m T W)
    (flat : S.Flat108 a x y d e) (hp : S.P (mult x (d-1)+mult y (e-1)-a)) :
    d=2 ∨ e=2 ∨ d=k ∨ e=l := by
  have := f.wide
  have := f.tall
  have := (S.endRange108 f.toRect108 f.dx).2
  have := (S.endRange108 (S.flipAxis108 f.toRect108) f.ey).2
  apply Classical.byContradiction
  intro no
  exact S.flatFour108 asym f g flat hp (i:=k+1-d) (j:=l+1-e)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
end P20.NS
