module

public import P20.Rectangle.Shapes.Middle108

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c : Int} {k l d m n R V T W i j I J h z : Nat}

structure Interior108 (a b x y c : Int) (k l d m n R V T W i j I J : Nat) : Prop where
  left : S.Stair108 a b x y c k l d l R V
  right : S.Stair108 b a y x c l k n m T W
  mx : m<k
  A : S.Step108 a x y l i j
  B : S.Step108 b y x m J I
  i0 : 1<i
  i1 : i<d
  j0 : 1<j
  J0 : 1<J
  J1 : J<n
  I0 : 1<I

theorem location108 (asym : S.AS) (f : S.Interior108 a b x y c k l d m n R V T W i j I J) :
    i+m=k+1 ∧ j<J ∧ j+J>l ∧ j+J≤l+2 := by
  have t := f.left
  have u := f.right
  have mx := f.mx
  have i0 := f.i0
  have i1 := f.i1
  have j0 := f.j0
  have J0 := f.J0
  have J1 := f.J1
  have I0 := f.I0
  have hj := f.A.down
  have hI := f.B.down
  have hd := (S.endRange108 t.toRect108 t.dx).2
  have hn := (S.endRange108 u.toRect108 u.dx).2
  have w := f.A.tip.1
  have v := f.B.tip.1
  have low : k<i+m := Nat.lt_of_not_ge (fun e =>
    S.rectAvoid108 t.toRect108 w (j:=j) (r:=m) (v:=1)
      (by simpa using u.ey.1) e (by omega))
  have no : ¬ S.Touch108 b x y (m-1) 1 := by
    intro r
    exact u.ey.2 (m-1) (by omega) (by simpa [Touch108] using r)
  have upper : i+m≤k+2 ∧ (i+m=k+2 → J≤2) := by
    rcases S.turn108 asym (S.flipRow108 t.toRect108) (I:=k+1-m) (J:=l-1)
      (by omega) (by omega) no with r|⟨_,_,r,_,_,b0⟩
    · have := f.A.first _ _ (by omega) r
      omega
    have := f.A.first _ _ (by omega) r
    have := f.B.first _ _ (by omega) (S.swapTouch108 b0)
    omega
  obtain ⟨r0,v0,a0⟩ := S.tipWord108 t.toRect108 f.A.tip (by omega) (by omega)
  obtain ⟨s0,w0,b0⟩ := S.tipWord108 u.toRect108 f.B.tip (by omega) (by omega)
  have := (S.stairCompare108 t u a0 (pointRev108 b0) (by omega) i0 hj
    (by omega) J0 hI).2.2
  have pair : i+m=k+1 ∧ j<J := by omega
  have lower : l<j+J := Nat.lt_of_not_ge (fun e =>
    S.rectAvoid108 t.toRect108 w (S.swapTouch108 v) (by omega) e)
  have cut : ¬ S.Touch108 a x y i (j-1) := fun e => by
    have := f.A.tip.2 i (j-1) (by omega) (by omega) e
    omega
  rcases S.turn108 asym t.toRect108 (I:=k-i) (J:=l+1-j)
    (by omega) (by omega) cut with r|⟨_,_,_,r,_⟩
  · have := f.B.first _ _ (by omega) (S.swapTouch108 r)
    omega
  have := f.B.first _ _ (by omega) (S.swapTouch108 r)
  omega

theorem thirdPosition108 (asym : S.AS)
    (f : S.Interior108 a b x y c k l d m n R V T W i j I J)
    (a2 : S.Step108 a x y j h z) (ih : i<h) (hd : h≤d) : h+I≤k+2 := by
  have pos := S.location108 asym f
  have := (S.endRange108 f.left.toRect108 f.left.dx).2
  have := f.j0
  have := f.i0
  have no : ¬ S.Touch108 a x y (h-1) (j-1) := fun r => by
    have := a2.first _ _ (by omega) r
    omega
  have bound (u : Nat) (v : S.Touch108 b x y u (l+1-j)) : I≤u := by
    by_cases b : u<m
    · have q := f.B.first _ _ b (S.swapTouch108 v)
      have eq : l+1-j=J := by omega
      rw [eq] at v
      by_cases d0 : I≤u
      · exact d0
      have := f.B.tip.2 J u (by omega) (by omega) (S.swapTouch108 v)
      omega
    have := f.B.down
    omega
  rcases S.turn108 asym f.left.toRect108 (I:=k+1-h) (J:=l+1-j)
    (by omega) (by omega) no with r|⟨_,_,r,_⟩ <;> have := bound _ r <;> omega
end P20.NS
