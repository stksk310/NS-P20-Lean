module

public import P20.MissingColour.ThreeCycle

@[expose] public section

namespace P20.NS
noncomputable section
variable (S : NS) {p i j k x y z : Int} {g : List Int}

/-- If both returns of a reflected pair are single, any extra input has the opposite label. -/
def NoCross := ∀ p i x j y, S.Atom x → S.Atom y → S.Entry p i x →
    S.Entry (S.F-p) j y → i≠j → S.P (p+i-j) → p+i-j=S.F-p

theorem midLink (asym : S.AS) (nc : S.NoCross) (mid : S.Mid p)
    (hx : S.Atom x) (hy : S.Atom y) (d : x≠y) (a : S.Entry p i x)
    (b : S.Entry p j y) : x=j ∨ y=i := by
  have ne : i≠j := by
    intro h
    subst j
    exact d (b.2.2 _ hx (S.atSingle a.1.1 a.2.1 a.2.2))
  have eq : S.F-p=p := by unfold Mid at mid; omega
  by_cases u : S.Uses (p+i) j
  · exact .inl (a.2.2 _ b.2.1 u).symm
  by_cases v : S.Uses (p+j) i
  · exact .inr (b.2.2 _ a.2.1 v).symm
  have r : S.P (p+i-j) := Classical.byContradiction (fun w =>
    u ((S.reflection asym p i j).mpr ⟨by rw [eq]; exact v,w⟩))
  have := nc _ _ _ _ _ hx hy a (by rw [eq]; exact b) ne r
  omega

theorem noThreeCenter (five : S.Five) (asym : S.AS) (nc : S.NoCross)
    (hx : S.Atom x) (hy : S.Atom y) (hz : S.Atom z) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (a : S.CenterAt x) (b : S.CenterAt y) (c : S.CenterAt z) : False := by
  obtain ⟨p,i,m,u⟩ := a
  obtain ⟨q,j,n,v⟩ := b
  obtain ⟨r,k,l,w⟩ := c
  have pq : p=q := by unfold Mid at *; omega
  have pr : p=r := by unfold Mid at *; omega
  subst q
  subst r
  have h := S.midLink asym nc m hx hy xy u v
  have t := S.midLink asym nc m hx hz xz u w
  have e := S.midLink asym nc m hy hz yz v w
  have distinct {x y i j} (ha : S.Atom x) (d : x≠y) (f : S.Entry p i x) (g : S.Entry p j y) :
      i≠j := by
    intro eq
    subst j
    exact d (g.2.2 _ ha (S.atSingle f.1.1 f.2.1 f.2.2))
  have := distinct hx xy u v
  have := distinct hy yz v w
  have := distinct hx xz u w
  rcases h with a|a
  · have b : z=i := by omega
    have d : y=k := by omega
    subst x; subst z; subst y
    exact S.singleCycle five m u v w
  · have b : x=k := by omega
    have d : z=j := by omega
    subst x; subst y; subst z
    exact S.singleCycle five m u w v

theorem centerCap107 (five : S.Five) (asym : S.AS) (nc : S.NoCross)
    (nd : g.Nodup) (atoms : ∀ z, z∈g ↔ S.Atom z) : num g S.CenterAt≤2 := by
  apply Int.le_of_not_gt
  intro h
  obtain ⟨x,y,hx,hy,u,v,d⟩ := numTwo nd (show 1<num g S.CenterAt by omega)
  have l := numAtMost (q:=S.CenterAt) nd [x,y] (by
    intro z hz w
    apply Classical.byContradiction
    intro no
    simp at no
    exact S.noThreeCenter five asym nc ((atoms _).mp hx) ((atoms _).mp hy)
      ((atoms _).mp hz) d (Ne.symm no.1) (Ne.symm no.2) u v w)
  simp only [List.length_cons,List.length_nil] at l
  omega
end
end P20.NS
