module

public import P20.MissingColour.CenterCap

@[expose] public section

namespace P20.NS
noncomputable section
variable (S : NS) {l g : List Int} {p i j : Int}

def Fill (p i j : Int) := S.Uses (p+i) j ∨
  (S.pureReturn p i ∧ i≠j ∧ S.P (p+i-j) ∧ p+i-j≠S.F-p)
def Alien (p : Int) := ∀ i, S.Atom i → S.pureReturn p i →
  ∃ j, S.Atom j ∧ i≠j ∧ S.P (p+i-j) ∧ p+i-j≠S.F-p
def massF (g : List Int) (p : Int) := tot g (fun i => num g (S.Fill p i))

theorem fillOpp (a : S.AS) (nc : S.NoCross) (hp : S.P p) (hi : S.Atom i)
    (hj : S.Atom j) (u : S.Fill p i j) (v : S.Fill (S.F-p) j i) : False := by
  rcases u with h|⟨⟨x,hx,s⟩,d,t,ne⟩
  · obtain ⟨r,n⟩ := (S.reflection a _ _ _).mp h
    rcases v with z|⟨_,_,w,_⟩
    · exact r z
    exact n (by rw [show p+i-j=S.F-(S.F-p+j-i) by omega]; exact S.reflect a w)
  rcases v with z|⟨⟨y,hy,b⟩,_,_,_⟩
  · have w := (S.reflection a _ _ _).mp z
    exact w.2 (by rw [show S.F-p+j-i=S.F-(p+i-j) by omega]; exact S.reflect a t)
  exact ne (nc p i x j y hx hy ⟨hp,hi,s⟩ ⟨S.reflect a hp,hj,b⟩ d t)

theorem fillLower (t : S.LargeAS l g) (hp : S.P p) (a : S.Alien p)
    (mi : i∈g) : 2≤num g (S.Fill p i) := by
  have hi := (t.atoms i).mp mi
  obtain ⟨b,c⟩ := S.pureCriterion t.atoms t.nd hp mi
  have d : S.occ g (p+i)≤num g (S.Fill p i) :=
    numMono (q:=S.Uses (p+i)) (fun _ _ h => .inl h)
  apply Int.le_of_not_gt
  intro h
  have e := c.mpr (by omega)
  obtain ⟨j,hj,n,w,z⟩ := a i hi e
  obtain ⟨x,hx,s⟩ := e
  have u := S.atSingle hp.1 hi s
  have eq := numUnique (q:=S.Fill p i) t.nd (by omega) ((t.atoms _).mpr hx)
    ((t.atoms _).mpr hj) (.inl u) (.inr ⟨⟨x,hx,s⟩,n,w,z⟩)
  subst j
  exact w.1.1 u

theorem fillUpper (t : S.LargeAS l g) (nc : S.NoCross) (hp : S.P p) :
    S.massF g p + S.massF g (S.F-p) ≤ 20 := by
  unfold massF num
  rw [totSwap g g (fun j i => bit (S.Fill (S.F-p) j i)),← totAdd]
  have b : tot g (fun _ => 4)=20 := by rw [totConst,t.len]; decide
  rw [← b]
  apply totLe
  intro i mi
  rw [← totAdd]
  have c := totLe (l:=g) (w:=fun j => bit (S.Fill p i j)+bit (S.Fill (S.F-p) j i))
      (v:=fun j => 1-bit (j=i)) (by
    intro j mj
    try dsimp only
    by_cases d : j=i
    · subst j
      have diag (r) (hr : S.P r) : ¬ S.Fill r i i := by
        rintro (u|⟨_,n,_⟩)
        · exact hr.1.1 (by unfold Uses at u; simpa using u)
        exact n rfl
      rw [miss (diag p hp),miss (diag _ (S.reflect t.asym hp)),hit (Eq.refl i)] <;> decide
    rw [miss d]
    by_cases u : S.Fill p i j
    · rw [hit u,miss (S.fillOpp t.asym nc hp ((t.atoms _).mp mi) ((t.atoms _).mp mj) u)] <;> decide
    rw [miss u]
    have := bitBounds (S.Fill (S.F-p) j i)
    omega)
  rw [totSub,totConst,t.len,show tot g (fun j => bit (j=i))=1 from
    (pointIndicator t.nd i).trans (hit mi)] at c
  exact c
end
end P20.NS
