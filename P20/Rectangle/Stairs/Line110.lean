module

public import P20.Rectangle.Stairs.Cap110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

def Full110 (a b x y c : Int) (k l : Nat) :=
  ∀ i j h n, S.F+b=mult x i+mult y j+mult a h+mult c n →
    i+n=k ∧ j+n=l ∧ h+1=n

theorem full110 (f : S.Mix109 a b x y c (M+1) l 0 0)
    (sum : p+q=S.F) (hq : S.P q)
    (pair : S.Pair110 x y a c b p q l M 0 ∨ S.Pair110 x y c a b p q l M 1) :
    S.Full110 a b x y c (M+1) l := by
  intro i j h n eq
  have mx := S.add (S.mult_mem f.hi.1 i) (S.mult_mem f.hj.1 j)
  have ra : S.mem (S.F+b-mult a h) := S.via (S.add mx (S.mult_mem f.hk.1 n)) (by omega)
  have rc : S.mem (S.F+b-mult c n) := S.via (S.add mx (S.mult_mem f.ha.1 h)) (by omega)
  have swap : x+y=a+c := by simpa using f.swap
  have g : S.Single (mult a h) a ∧ S.Single (mult c n) c := by
    rcases pair with t|t
    · exact ⟨S.capZ110 f.toFrame t ra,S.capW110 f.toFrame t swap sum hq rc⟩
    have v0 := S.turn109 f.toFrame
    exact ⟨S.capW110 v0 t (by omega) sum hq ra,S.capZ110 v0 t rc⟩
  obtain ⟨m,_,h0,h1,h2,h3⟩ := S.line109 f eq g.1 g.2
  simp only [Nat.zero_add,Nat.mul_one] at h2 h3
  omega

def Div110 (b p : Int) := S.mem p ∧ S.mem (S.F+b-p)
def Word110 (x y a c : Int) (i j h n : Nat) := mult x i+mult y j+mult a h+mult c n
def Fit110 (k l i j h n : Nat) :=
  i+h<k ∧ j+h<l ∧ i+n≤k ∧ j+n≤l

theorem topWord110 (f : S.Mix109 a b x y c k l 0 0) (hm : 0<m) (mk : m≤k) (ml : m≤l) :
    S.F+b=Word110 x y a c (k-m) (l-m) (m-1) m := by
  have step := scalePair109 f.swap m
  simp only [Nat.zero_add,Nat.mul_one] at step
  have eq := f.eq
  have h0 := mult_split x (k-m) m
  have h1 := mult_split y (l-m) m
  rw [Nat.sub_add_cancel mk] at h0
  rw [Nat.sub_add_cancel ml] at h1
  have := predMult a hm
  unfold Word110
  omega

theorem divWord110 (f : S.Mix109 a b x y c k l 0 0) (fit : Fit110 k l i j h n) :
    S.Div110 b (Word110 x y a c i j h n) := by
  unfold Fit110 at fit
  let m := max (h+1) n
  have eq := S.topWord110 f (m:=m) (by unfold m;omega) (by unfold m;omega) (by unfold m;omega)
  have lo : h+1≤m := Nat.le_max_left _ _
  have hi : n≤m := Nat.le_max_right _ _
  have l1 := S.diffMult f.hi.1 (show i≤k-m by unfold m;omega)
  have l2 := S.diffMult f.hj.1 (show j≤l-m by unfold m;omega)
  have l3 := S.diffMult f.ha.1 (show h≤m-1 by omega)
  have l4 := S.diffMult f.hk.1 hi
  unfold Word110 at *
  exact ⟨S.add (S.add (S.add (S.mult_mem f.hi.1 i) (S.mult_mem f.hj.1 j))
    (S.mult_mem f.ha.1 h)) (S.mult_mem f.hk.1 n),
    S.via (S.add (S.add l1 l2) (S.add l3 l4)) (by omega)⟩
end P20.NS
