module

public import P20.Rectangle.Stairs.Pure110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

structure Pair110 (x y z w b p q : Int) (l M d : Nat) : Prop where
  lower : 4≤M
  tall : M≤l
  pb : S.Strip109 x y z (p+b) (M+1) l 0 (l-M) (M+d)
  qz : S.Strip109 x y w (q+z) (M+1) l 1 0 (M-d)
  qb : S.Strip109 x y z (q+b) (M+1) l (M-1) 0 (2+d)
  pz : S.Strip109 x y w (p+z) (M+1) l 0 (l-2) (2-d)
  pw : S.Lane109 x y b (p+w) (M+1) l
  qw : S.Lane109 x y b (q+w) (M+1) l

def Canon110 (x y z w b p q : Int) (k l d : Nat) :=
  ∃ M, k=M+1 ∧ S.Pair110 x y z w b p q l M d

theorem normal110 (f : S.Frame z b x y w) (cy : S.Critical y (l+1))
    (swap : x+y=mult z (u+1)+mult w (v+1)) (sum : p+q=S.F) (hq : S.P q)
    (r : S.Strip109 x y z (p+b) k l 0 j (M*(u+1)+d))
    (g : S.Strip109 x y w (q+z) k l I 0 (M*(v+1)-d))
    (R : S.Strip109 x y z (q+b) k l i 0 (2*(u+1)+d))
    (G : S.Strip109 x y w (p+z) k l 0 J (2*(v+1)-d))
    (l1 : S.Lane109 x y b (p+w) k l) (l2 : S.Lane109 x y b (q+w) k l)
    (low : 4≤M) (op : v=0) (h1 : I+M=k) (h2 : j+M=l) (h3 : i+2=k) (h4 : J+2=l) :
    u=0 ∧ S.Canon110 x y z w b p q k l d := by
  obtain ⟨rfl,rfl⟩ := S.twoAxisLimit110 f cy swap sum hq G (by omega) g l2
  subst v
  have ek : k=M+1 := by omega
  rw [ek] at r g R G l1 l2 ⊢
  rw [show j=l-M by omega] at r
  rw [show i=M-1 by omega] at R
  rw [show J=l-2 by omega] at G
  simp only [Nat.zero_add,Nat.mul_one] at r g R G
  exact ⟨rfl,M,rfl,by exact ⟨low,by omega,r,g,R,G,l1,l2⟩⟩
end P20.NS
