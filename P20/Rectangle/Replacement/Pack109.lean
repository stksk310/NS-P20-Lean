module

public import P20.Rectangle.Replacement.Fits109

@[expose] public section

namespace P20.NS
variable {K L r i j h u v t U V T : Nat}

def Axis109 (K r i h u t : Nat) :=
  (i+u=K+1 ∧ t=0) ∨ (i+u=K ∧ h+t=r+1)

theorem axes109 (x : i≤K) (y : j≤L) (a : h≤r)
    (m : Minimal109 K L r i j h u v t) :
    (v=0 ∧ Axis109 K r i h u t) ∨ (u=0 ∧ Axis109 L r j h v t) := by
  obtain ⟨f,g,l,z,b,c,d⟩ := m
  unfold Fits109 at *
  by_cases hi : K<i+u
  · exact .inl ⟨by omega,.inl ⟨by omega,by omega⟩⟩
  by_cases hj : L<j+v
  · exact .inr ⟨by omega,.inl ⟨by omega,by omega⟩⟩
  have big : r<h+t := by omega
  have edge : i+u=K ∨ j+v=L := by omega
  rcases edge with e|e
  · exact .inl ⟨by omega,.inr ⟨e,by omega⟩⟩
  exact .inr ⟨by omega,.inr ⟨e,by omega⟩⟩

def Pack109 (K L r i j h u v t U V T : Nat) :=
  i+u+U≤K+K ∧ j+v+V≤L+L ∧ Fits109 (K+K) (L+L) (r+r) (i+u+U) (j+v+V) (h+t+T)

theorem sameAxis109 (k : 1≤K) (l : 1≤L) (x : i≤K) (y : j≤L) (a : h≤r)
    (m : Axis109 K r i h u t) (n : Axis109 K r i h U T)
    (hu : u≤K) (ht : t≤r) (hU : U≤K) (hT : T≤r)
    (no : ¬ Pack109 K L r i j h u 0 t U 0 T) :
    u=K ∧ U=K ∧ ((i=1 ∧ t=0 ∧ T=0) ∨ (i=0 ∧ t=r ∧ T=r)) := by
  unfold Pack109 Fits109 at no
  rcases m with m|m <;> rcases n with n|n <;> omega

theorem packClass109 (k : 1≤K) (l : 1≤L) (x : i≤K) (y : j≤L) (a : h≤r)
    (m : Minimal109 K L r i j h u v t) (n : Minimal109 K L r i j h U V T)
    (no : ¬ Pack109 K L r i j h u v t U V T) :
    (u=K ∧ U=K ∧ v=0 ∧ V=0 ∧ ((i=1 ∧ t=0 ∧ T=0) ∨ (i=0 ∧ t=r ∧ T=r))) ∨
    (v=L ∧ V=L ∧ u=0 ∧ U=0 ∧ ((j=1 ∧ t=0 ∧ T=0) ∨ (j=0 ∧ t=r ∧ T=r))) := by
  rcases axes109 x y a m with ⟨rfl,hx⟩|⟨rfl,hy⟩ <;>
    rcases axes109 x y a n with ⟨rfl,hX⟩|⟨rfl,hY⟩
  · have w := sameAxis109 k l x y a hx hX m.ux m.ta n.ux n.ta no
    exact .inl ⟨w.1,w.2.1,rfl,rfl,w.2.2⟩
  · have := m.ux
    have := m.ta
    have := n.vy
    have := n.ta
    unfold Pack109 Fits109 at no
    exfalso
    rcases hx with hx|hx <;> rcases hY with hY|hY <;> omega
  · have := m.vy
    have := m.ta
    have := n.ux
    have := n.ta
    unfold Pack109 Fits109 at no
    exfalso
    rcases hy with hy|hy <;> rcases hX with hX|hX <;> omega
  have w := sameAxis109 l k y x a hy hY m.vy m.ta n.vy n.ta (by
    unfold Pack109 Fits109 at *
    omega)
  exact .inr ⟨w.1,w.2.1,rfl,rfl,w.2.2⟩
end P20.NS
