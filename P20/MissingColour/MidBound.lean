module

public import P20.MissingColour.MinusWheel

@[expose] public section

namespace P20.NS
variable (S : NS) {p : Int} {x : Ix5 → Int} {A B : Ix5 → Nat}

theorem oneOrbitFour (five : S.Five) (asym : S.AS) (mid : S.Mid p) (w : Int)
    (hit : ∀ v h y, S.Atom y → S.Entry v h y → v=w ∨ v=S.F-w) : S.Bound 4 := by
  intro l nd all
  apply subLength l [S.F,p,w,S.F-w] nd
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  apply Classical.byContradiction
  intro no
  have f : v≠S.F := fun e => no (.inl e)
  have a : S.Missing v := by
    intro y hy h e
    have := hit v h y hy e
    omega
  have b : S.Missing (S.F-v) := by
    intro y hy h e
    have := hit _ h y hy e
    omega
  have := (S.missingEquality five asym ⟨all _ hv,f⟩ a b).1
  unfold Mid at *
  omega

theorem minusFour (five : S.Five) (asym : S.AS) (t : S.Wheel x p)
    (hp : S.P p) (mid : S.Mid p) (r : WheelRows x p A B) (m : WMinus x p) :
    S.Bound 4 :=
  S.oneOrbitFour five asym mid (env5 x p A) (fun _ _ _ => S.minusPure t hp mid asym r m)

def StrictSite (S : NS) (x : Ix5 → Int) (A B : Ix5 → Nat) (i : Ix5) :=
  B (i+4)<A i ∧ ∃ v, S.Entry v (x (i+2)) (x (i+1))

theorem plusFour (five : S.Five) (asym : S.AS) (t : S.Wheel x p) (mid : S.Mid p)
    (r : WheelRows x p A B) (u : WPlus x p)
    (one : ∀ i j, S.StrictSite x A B i → S.StrictSite x A B j → i=j) : S.Bound 4 := by
  have unique (v h y) (hy : S.Atom y) (e : S.Entry v h y) :
      ∃ i, S.StrictSite x A B i ∧ h=x (i+2) ∧ v+h=mult (x (i+1)) (A i) := by
    obtain ⟨j,f⟩ := t.all _ hy
    have w : x (j+4+1)=y := by rw [(by decide : ∀ j : Ix5, j+4+1=j) j,f]
    rw [← w] at e
    obtain ⟨a,b,c⟩ := S.plusEntry t mid r u e
    subst h
    exact ⟨_,⟨c,v,e⟩,rfl,a⟩
  by_cases ex : ∃ v h y, S.Atom y ∧ S.Entry v h y
  · obtain ⟨w,b,z,hz,e⟩ := ex
    obtain ⟨i,d,a,c⟩ := unique _ _ _ hz e
    apply S.oneOrbitFour five asym mid w
    intro v h y hy l
    obtain ⟨j,f,k,q⟩ := unique _ _ _ hy l
    have := one i j d f
    subst j
    omega
  · exact S.oneOrbitFour five asym mid p (fun v h y hy e => (ex ⟨v,h,y,hy,e⟩).elim)
end P20.NS
