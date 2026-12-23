module

public import P20.Rectangle.Complement.Shift112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

structure Double112 (a b x y c : Int) (k l d e n m R V T W : Nat) : Prop where
  asym : S.AS
  f : S.Stair108 a b x y c k l d e R V
  g : S.Stair108 b a y x c l k n m T W
  fl : S.Flat108 a x y d e
  gl : S.Flat108 b y x n m

theorem clean112 (D : S.Double112 a b x y c k l d e n m R V T W)
    (hi : 0<i) (hj : 0<j) (id0 : i<d) (im : i<m) (je : j<e) (jn : j<n) :
    ¬ S.Uses (mult x i+mult y j) c := by
  intro use
  have f := D.f
  have na : ¬ S.Uses (mult x i+mult y j) a :=
    fun u0 => by have := (S.flatIff108 f D.fl hi hj).mp u0;omega
  have nb : ¬ S.Uses (mult x i+mult y j) b := by
    intro u0
    have := (S.flatIff108 D.g D.gl hj hi).mp (S.swapTouch108
      (show S.Touch108 b x y i j from u0))
    omega
  obtain ⟨I,J,h,eq,h0⟩ := S.extractijk_k f.toFrame use na nb
  simp [word5] at eq
  by_cases le : j+e≤l+1
  · exact S.noShift112 f id0 le h0 eq
  have hd := (S.endRange108 f.toRect108 f.dx).2
  have he := (S.endRange108 (S.flipAxis108 f.toRect108) f.ey).2
  have ik : i+d≤k+1 := by
    apply Nat.le_of_not_gt
    intro gt
    exact nb ((S.threshold108 D.asym f D.fl hi hj (by omega) (by omega)).mpr
      (.inr (.inr ⟨by omega,by omega,.inl (by omega)⟩)))
  by_cases le' : i+m≤k+1
  · exact S.noShift112 D.g (I:=J) (J:=I) jn le' h0 (by omega)
  have hm := (S.endRange108 (S.flipAxis108 D.g.toRect108) D.g.ey).2
  have hn := (S.endRange108 D.g.toRect108 D.g.dx).2
  have block : ¬ S.Touch108 b x y (m-1) (n-1) := fun w0 => D.gl (S.swapTouch108 w0)
  rw [S.threshold108 D.asym f D.fl (by omega) (by omega) (by omega) (by omega)] at block
  exact block (.inr (.inr ⟨by omega,by omega,.inr (.inl (by omega))⟩))

end P20.NS
