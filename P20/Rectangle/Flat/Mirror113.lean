module

public import P20.Rectangle.Flat.Six113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z v : Int}

theorem mirrorTwo113 (t : S.LargeAS l g) (vis : S.Visible107 l g)
    (nc : S.NoCross) (hz : S.Atom z) (e : S.Entry p i z)
    (n : S.inp g (p+i)=3) (hj : S.Atom j) (ne : i≠j)
    (hq : S.P (p+i-j)) (co : p+i-j≠S.F-p) : S.occ g (S.F-p+j)=2 := by
  have mj := (t.atoms _).mpr hj
  have mi := (t.atoms _).mpr e.2.1
  have hp := S.reflect t.asym e.1
  obtain ⟨pos,iff0⟩ := S.pureCriterion t.atoms t.nd hp mj
  by_cases one : S.occ g (S.F-p+j)=1
  · obtain ⟨y,hy,u⟩ := iff0.mpr one
    exact (co (nc _ _ _ _ _ hz hy e ⟨hp,hj,u⟩ ne hq)).elim
  by_cases wide : 3≤S.occ g (S.F-p+j)
  · have e' : S.Entry (p+i-j) j z :=
      ⟨hq,hj,by rw [show p+i-j+j=p+i by omega];exact e.2.2⟩
    obtain ⟨a,b,ha,hb,ab⟩ := S.needTwo113 t nc hz e n mj ne wide
    obtain ⟨c,d,hc,hd,cd⟩ := S.needTwo113 t nc hz e'
      (by rw [show p+i-j+j=p+i by omega];exact n) mi (Ne.symm ne)
      (by rw [show S.F-(p+i-j)+i=S.F-p+j by omega];exact wide)
    exact (S.six113 t vis nc ⟨hz,p,i,e,n⟩ (by omega) co ha hb hc hd ab cd).elim
  omega

end
end P20.NS
