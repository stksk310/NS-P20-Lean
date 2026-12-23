module

public import P20.Rectangle.Flat.Triad113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z v A a b c x d : Int}

theorem occThree113 (t : S.LargeAS l g)
    (ha : S.Atom a) (hb : S.Atom b) (hc : S.Atom c)
    (ua : S.Uses v a) (ub : S.Uses v b) (uc : S.Uses v c)
    (ab : a≠b) (bc : b≠c) (ac : a≠c) : 3≤S.occ g v := by
  obtain ⟨L,_,m,e⟩ := selectNum t.nd (S.Uses v)
  have le := subLength [a,b,c] L (by simp [ab,bc,ac]) (by
    intro i mi
    apply (m i).mpr
    simp at mi
    rcases mi with h|h|h <;> subst i
    · exact ⟨(t.atoms _).mpr ha,ua⟩
    · exact ⟨(t.atoms _).mpr hb,ub⟩
    exact ⟨(t.atoms _).mpr hc,uc⟩)
  simp at le
  unfold occ;omega

theorem lightPair113 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (f : S.Triad113 a b c x d A) (n : S.inp g A=3) :
    ∃ i j, (i=a ∨ i=b ∨ i=c) ∧ (j=a ∨ j=b ∨ j=c) ∧ i≠j ∧
      S.occ g (S.F-A+d+i)≤2 ∧ S.occ g (S.F-A+d+j)≤2 := by
  have nd := f.nd
  simp at nd
  have aux (i j) (hi : S.Atom i) (hj : S.Atom j)
      (ei : i=a ∨ i=b ∨ i=c) (ej : j=a ∨ j=b ∨ j=c) (ne : i≠j) :
      S.occ g (S.F-A+d+i)≤2 ∨ S.occ g (S.F-A+d+j)≤2 := by
    have u := S.singleWide113 t vis nc f.hj (S.triEntry113 f hi ei)
      (S.triEntry113 f hj ej) (by simpa using n) ne
      ((t.atoms _).mpr f.hk) ((t.atoms _).mpr f.hk)
      (by omega) (by omega) (by omega) (by omega)
    rw [show S.F-(A-i)+d=S.F-A+d+i by omega,show S.F-(A-j)+d=S.F-A+d+j by omega] at u
    by_cases li : S.occ g (S.F-A+d+i)≤2
    · exact .inl li
    exact .inr (Int.le_of_not_gt (fun h => u (by omega) (by omega)))
  have ab := aux a b f.ha f.hx (by omega) (by omega) (by omega)
  have ac := aux a c f.ha f.hi (by omega) (by omega) (by omega)
  have bc := aux b c f.hx f.hi (by omega) (by omega) (by omega)
  by_cases la : S.occ g (S.F-A+d+a)≤2
  · rcases bc with h|h
    · exact ⟨a,b,by omega,by omega,by omega,la,h⟩
    exact ⟨a,c,by omega,by omega,by omega,la,h⟩
  exact ⟨b,c,by omega,by omega,by omega,by omega,by omega⟩

end
end P20.NS
