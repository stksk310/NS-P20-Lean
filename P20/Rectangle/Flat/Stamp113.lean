module

public import P20.Rectangle.Flat.Only113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z v : Int}

theorem fillBill113 (g : List Int) (p i : Int) :
    2*num g (S.Fill p i) ≤ tot g (S.weight113 p i) := by
  unfold num
  rw [←totMul]
  apply totLe
  intro j _
  dsimp only [weight113]
  have := bitBounds (S.Uses (p+i) j)
  have := bitBounds (S.pureReturn p i ∧ i≠j ∧ S.P (p+i-j))
  have := bitBounds (S.pureReturn p i ∧ i≠j ∧ S.P (p+i-j) ∧ p+i-j≠S.F-p)
  by_cases f : S.Fill p i j
  · rw [hit f]
    rcases f with h|h
    · rw [hit h];omega
    rw [hit h,hit (show S.pureReturn p i ∧ i≠j ∧ S.P (p+i-j) from ⟨h.1,h.2.1,h.2.2.1⟩)]
    omega
  rw [miss f];omega

theorem needStamp113 (t : S.LargeAS l g) (nc : S.NoCross) (hz : S.Atom z)
    (e : S.Entry p i z) (n : S.inp g (p+i)=3) (a : S.Alien p)
    (b : S.Alien (S.F-p)) : False := by
  have le := S.totalBound113 t nc e.1
  have mi := (t.atoms _).mpr e.2.1
  have bd := S.pureBound113 t e.1 mi ⟨z,hz,e.2.2⟩
  have small := totStrict113 (a:=fun _ => 4) (b:=fun j => tot g (S.weight113 p j)) mi
    (fun j mj => by
      try dsimp only
      have := S.fillLower t e.1 a mj
      have := S.fillBill113 g p j
      omega) (by omega)
  have other := totLe (l:=g) (w:=fun _ => 4) (v:=fun j => tot g (S.weight113 (S.F-p) j))
    (fun j mj => by
      try dsimp only
      have := S.fillLower t (S.reflect t.asym e.1) b mj
      have := S.fillBill113 g (S.F-p) j
      omega)
  rw [totConst,t.len] at small other
  unfold total113 at le
  omega

theorem mono113 (t : S.LargeAS l g) (nc : S.NoCross) (hz : S.Atom z)
    (e : S.Entry p i z) (n : S.inp g (p+i)=3) :
    ∃ y∈g, y≠z ∧ (∃ q j, (q=p ∨ q=S.F-p) ∧ S.Entry q j y) ∧
      ∀ q j, S.Entry q j y → q=p ∨ q=S.F-p := by
  apply Classical.byContradiction
  intro no
  have alien (q) (hq : S.P q) (eq : q=p ∨ q=S.F-p) : S.Alien q := by
    rintro j hj ⟨y,hy,u⟩
    have o : S.Entry q j y := ⟨hq,hj,u⟩
    apply Classical.byContradiction
    intro h
    have all (r k) (f : S.Entry r k y) : r=p ∨ r=S.F-p := by
      have := S.monoAt hy o h r k f
      omega
    apply no
    refine ⟨y,(t.atoms _).mpr hy,?_,⟨q,j,eq,o⟩,all⟩
    intro same
    subst y
    have bound := numAtMost (q:=fun k => S.P (p+i-k)) t.nd [i,p+i-(S.F-p)] (by
      intro k mk hp
      have entry : S.Entry (p+i-k) k z :=
        ⟨hp,(t.atoms _).mp mk,by rw [show p+i-k+k=p+i by omega];exact e.2.2⟩
      have := all _ _ entry
      simp;omega)
    simp at bound
    unfold inp at n
    omega
  exact S.needStamp113 t nc hz e n (alien p e.1 (.inl rfl))
    (alien _ (S.reflect t.asym e.1) (.inr rfl))

end
end P20.NS
