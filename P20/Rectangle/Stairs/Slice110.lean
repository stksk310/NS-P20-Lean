module

public import P20.Rectangle.Stairs.Steep110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}
variable {R V T W r s H t B D Z U : Nat}

theorem slice110 (f : S.Rect108 a b x y c k l)
    (ok : S.mem (S.F+b-mult x i-mult c v)) :
    ∃ I J s h, Point108 a x y I J s h c ∧ I+i≤k ∧ J≤l ∧ v≤h := by
  obtain ⟨A,B,X,Y,C,eq⟩ := S.factor5 f.toFrame ok
  have wd : S.F+b=word5 a b x y c A B (X+i) Y (C+v) := by
    unfold word5 at *
    rw [mult_split,mult_split];omega
  obtain ⟨_,u,w,t0⟩ := (S.gateWords108 f).mp wd
  exact ⟨_,_,_,_,t0,by omega,by omega,by omega⟩

theorem replaceCut110 (f : S.Rect108 a b x y c k l)
    (q0 : Point108 b x y 1 l t H c)
    (ok : S.Uses (mult x (i+1)+mult c (V+1)) b) (le : i+2≤k) (vh : V<H) :
    ∃ I J s h, Point108 b x y I J s h c ∧ I≤i+2 ∧ I≤k ∧ J≤l ∧
      H≤h+V+1 ∧ h<H := by
  have nd := f.nd
  simp at nd
  obtain ⟨A,B,X,Y,C,eq⟩ := S.factor5 f.toFrame ok
  unfold word5 at eq
  have lim : C<V+1 := by
    apply Nat.lt_of_not_ge
    intro ge
    have := S.shortSingle f.xcrit (show i+1<k+1 by omega) b f.hx
      (S.via (S.add (S.add (S.add (S.add (S.mult_mem f.ha.1 A)
      (S.mult_mem f.hx.1 B)) (S.mult_mem f.hi.1 X)) (S.mult_mem f.hj.1 Y))
      (S.diffMult f.hk.1 ge)) (by omega))
    omega
  have wd : S.F+a=word5 b a x y c (t+B+1) A (X+(k-(i+2))) Y (C+(H-(V+1))) := by
    have e0 := f.eq
    have e1 := mult_split x (k-(i+2)) (i+2)
    rw [Nat.sub_add_cancel le,nextMult x (i+1)] at e1
    have e2 := mult_split c (H-(V+1)) (V+1)
    rw [Nat.sub_add_cancel vh] at e2
    unfold Point108 at q0
    rw [nextMult b,nextMult x,zeroMult] at q0
    unfold word5
    rw [nextMult b,mult_split b,mult_split x,mult_split c]
    omega
  obtain ⟨_,u,w,t0⟩ := (S.gateWords108 (S.flipRow108 f)).mp wd
  exact ⟨_,_,_,_,t0,by omega,by omega,by omega,by omega,by omega⟩

theorem reflectCut110 (asym : S.AS) (hx : S.Atom x)
    (no : ¬ S.mem (S.F+b-mult x i-mult c (V+1))) :
    S.Uses (mult x (i+1)+mult c (V+1)) b := by
  unfold Uses
  rw [nextMult x]
  by_cases u : S.mem (mult x i+mult c (V+1)-b)
  · exact S.via (S.add u hx.1) (by omega)
  have := asym _ u (fun w => no (S.via w (by omega)))
  exact S.via (this.2 x hx.1 hx.2.1) (by omega)

end P20.NS
