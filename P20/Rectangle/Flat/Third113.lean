module

public import P20.Rectangle.Flat.TwoMarks113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z v : Int}

theorem apart113 (t : S.LargeAS l g) (p q : Int) :
    ∃ r∈l, r≠p ∧ r≠S.F-p ∧ r≠q ∧ r≠S.F-q := by
  apply Classical.byContradiction
  intro h
  have le := subLength l [p,S.F-p,q,S.F-q] t.complete.1 (by
    intro r mr
    have : ¬ (r≠p ∧ r≠S.F-p ∧ r≠q ∧ r≠S.F-q) := fun a => h ⟨r,mr,a⟩
    simp;omega)
  simp at le
  have := t.big
  omega

theorem visible113 (t : S.LargeAS l g) (vis : S.Visible107 l g)
    (hp : S.P p) : ∃ z∈g, ∃ q i, (q=p ∨ q=S.F-p) ∧ S.Entry q i z := by
  have aux (q) (hq : S.P q) (low : S.Low q) :
      ∃ z∈g, ∃ r i, (r=q ∨ r=S.F-q) ∧ S.Entry r i z := by
    have n := vis.1 q ((t.complete.2 _).mpr hq) low
    obtain ⟨z,mz,_,e⟩ := (numPos t.nd).mp n
    rcases e with ⟨i,e⟩|⟨i,e⟩
    · exact ⟨z,mz,q,i,.inl rfl,e⟩
    exact ⟨z,mz,_,i,.inr rfl,e⟩
  by_cases m : S.Mid p
  · obtain ⟨z,mz,r,i,h,e⟩ := vis.2 p ((t.complete.2 _).mpr hp) m
    exact ⟨z,mz,r,i,.inl (by unfold Mid at h m;omega),e⟩
  by_cases lo : S.Low p
  · exact aux p hp lo
  obtain ⟨z,mz,r,i,h,e⟩ := aux _ (S.reflect t.asym hp) (by unfold Mid at m;unfold Low at *;omega)
  exact ⟨z,mz,r,i,by omega,e⟩

theorem other113 (t : S.LargeAS l g) (vis : S.Visible107 l g)
    (nc : S.NoCross) (tri : S.Triple113 g z) (hp : S.P p) :
    ∃ y∈g, y≠z ∧ ∃ q i, (q=p ∨ q=S.F-p) ∧ S.Entry q i y := by
  obtain ⟨y,my,r,i,h,e⟩ := S.visible113 t vis hp
  by_cases d : y=z
  · subst y
    obtain ⟨hz,q,j,w,n⟩ := tri
    obtain ⟨u,mu,ne,⟨a,b,o,f⟩,_⟩ := S.mono113 t nc hz e
      (by rw [S.sameColumn hz e w];exact n)
    exact ⟨u,mu,ne,a,b,by omega,f⟩
  exact ⟨y,my,d,r,i,h,e⟩

theorem notExclusive113 (t : S.LargeAS l g) (tri : S.Triple113 g z)
    (p : Int) : ¬S.exclusive113 p z := by
  obtain ⟨hz,r,i,e,n⟩ := tri
  rintro ⟨_,_,all⟩
  have le := numAtMost (q:=fun k => S.P (r+i-k)) t.nd [r+i-p,r+i-(S.F-p)] (by
    intro k mk hp
    have entry : S.Entry (r+i-k) k z :=
      ⟨hp,(t.atoms _).mp mk,by rw [show r+i-k+k=r+i by omega];exact e.2.2⟩
    have := all _ _ entry
    simp;omega)
  simp at le
  unfold inp at n
  omega

end
end P20.NS
