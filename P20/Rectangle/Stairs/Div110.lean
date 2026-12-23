module

public import P20.Rectangle.Stairs.Line110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

theorem wordOf110 (f : S.Rect108 a b x y c k l) (h0 : S.Div110 b p) :
    ∃ i j h n, p=Word110 x y a c i j h n := by
  obtain ⟨A,I,J,C,r⟩ := S.extractaijk_ f.toFrame h0.1 (fun t => S.gap
    (S.via (S.add h0.2 (show S.mem (p-b) from t)) (by omega)))
  exact ⟨I,J,A,C,by simp only [word5,zeroMult] at r;unfold Word110;omega⟩

theorem divComp110 (h0 : S.Div110 b p) : S.Div110 b (S.F+b-p) :=
  ⟨h0.2,S.via h0.1 (by omega)⟩

theorem together110 {r s t u} (full : S.Full110 a b x y c k l)
    (eq : S.F+b=Word110 x y a c i j h n + Word110 x y a c r s t u) :
    i+r+(n+u)=k ∧ j+s+(n+u)=l ∧ h+t+1=n+u := by
  apply full
  simp only [Word110,mult_split] at *
  omega

theorem fitWord110 (f : S.Rect108 a b x y c k l) (full : S.Full110 a b x y c k l)
    (h0 : S.Div110 b (Word110 x y a c i j h n)) : Fit110 k l i j h n := by
  obtain ⟨r,s,t,u0,e0⟩ := S.wordOf110 f (S.divComp110 h0)
  have := S.together110 (i:=i) (j:=j) (h:=h) (n:=n) (r:=r) (s:=s) (t:=t) (u:=u0)
    full (by omega)
  unfold Fit110
  omega

theorem normWord110 (f : S.Mix109 a b x y c k l 0 0) (full : S.Full110 a b x y c k l)
    (h0 : S.Div110 b p) :
    ∃ i j h n, p=Word110 x y a c i j h n ∧ Fit110 k l i j h n ∧ (i=0 ∨ j=0) := by
  obtain ⟨i,j,h,n,r⟩ := S.wordOf110 f.toRect108 h0
  let d := min i j
  have step := scalePair109 f.swap d
  simp only [Nat.zero_add,Nat.mul_one] at step
  have h1 := mult_split x (i-d) d
  have h2 := mult_split y (j-d) d
  rw [Nat.sub_add_cancel (Nat.min_le_left _ _)] at h1
  rw [Nat.sub_add_cancel (Nat.min_le_right _ _)] at h2
  have g : p=Word110 x y a c (i-d) (j-d) (h+d) (n+d) := by
    simp only [Word110,mult_split] at r ⊢;omega
  exact ⟨_,_,_,_,g,S.fitWord110 f.toRect108 full (g ▸ h0),by unfold d;omega⟩

theorem unique110 {i' j' h' n'} (f : S.Rect108 a b x y c k l) (full : S.Full110 a b x y c k l)
    (h0 : S.Div110 b p)
    (e1 : p=Word110 x y a c i j h n) (e2 : p=Word110 x y a c i' j' h' n')
    (s0 : i=0 ∨ j=0) (s1 : i'=0 ∨ j'=0) : i=i' ∧ j=j' ∧ h=h' ∧ n=n' := by
  obtain ⟨r,s,t,u0,e0⟩ := S.wordOf110 f (S.divComp110 h0)
  have h1 := S.together110 (i:=i) (j:=j) (h:=h) (n:=n) (r:=r) (s:=s) (t:=t) (u:=u0)
    full (by omega)
  have h2 := S.together110 (i:=i') (j:=j') (h:=h') (n:=n') (r:=r) (s:=s) (t:=t) (u:=u0)
    full (by omega)
  omega
end P20.NS
