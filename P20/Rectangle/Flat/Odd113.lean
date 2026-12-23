module

public import P20.Rectangle.Flat.Three113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z v : Int}

theorem lone113 (t : S.LargeAS l g) (sz : S.inp g v=3) :
    ∃ i∈g, S.P (v-i) ∧ ∀ j∈g, i≠j → v-j≠S.F-(v-i) := by
  obtain ⟨d,nd,md,n⟩ := selectNum t.nd (fun i => S.P (v-i))
  unfold inp at sz
  have len : d.length=3 := by omega
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c, d=[a,b,c] := by
    cases d with
    | nil => simp at len
    | cons a d =>
      cases d with
      | nil => simp at len
      | cons b d =>
        cases d with
        | nil => simp at len
        | cons c d =>
          have : d=[] := by simpa using len
          exact ⟨a,b,c,by rw [this]⟩
  apply Classical.byContradiction
  intro no
  have partner (i : Int) (hi : i∈[a,b,c]) :
      ∃ j∈[a,b,c], i≠j ∧ v-j=S.F-(v-i) := by
    obtain ⟨mi,hp⟩ := (md i).mp hi
    apply Classical.byContradiction
    intro miss0
    apply no
    refine ⟨i,mi,hp,?_⟩
    intro j mj ne eq
    have hq := S.reflect t.asym hp
    rw [←eq] at hq
    exact miss0 ⟨j,(md j).mpr ⟨mj,hq⟩,ne,eq⟩
  obtain ⟨i,hi,h0,e0⟩ := partner a (by simp)
  obtain ⟨j,hj,h1,e1⟩ := partner b (by simp)
  obtain ⟨k,hk,h2,e2⟩ := partner c (by simp)
  simp at nd hi hj hk
  omega

theorem loneBound113 (t : S.LargeAS l g) (hp : S.P p) (mi : i∈g)
    (pure : S.pureReturn p i)
    (solo : ∀ j∈g, i≠j → p+i-j≠S.F-p) :
    2*S.inp g (p+i) ≤ tot g (S.weight113 p i) := by
  have b := totLe (l:=g)
    (w:=fun j => 2*bit (S.Uses (p+i) j)+2*bit (S.P (p+i-j))-2*bit (j=i))
    (v:=S.weight113 p i) (by
      intro j mj
      dsimp only [weight113]
      have := bitBounds (S.P (p+i-j))
      by_cases a : i=j
      · subst j
        rw [hit (Eq.refl i)]
        have := bitBounds (S.pureReturn p i ∧ i≠i ∧ S.P (p+i-i))
        have := bitBounds (S.pureReturn p i ∧ i≠i ∧ S.P (p+i-i) ∧ p+i-i≠S.F-p)
        omega
      rw [miss (Ne.symm a)]
      by_cases h : S.P (p+i-j)
      · rw [hit h,hit (show S.pureReturn p i ∧ i≠j ∧ S.P (p+i-j) from ⟨pure,a,h⟩),
          hit (show S.pureReturn p i ∧ i≠j ∧ S.P (p+i-j) ∧ p+i-j≠S.F-p from ⟨pure,a,h,solo j mj a⟩)]
        omega
      rw [miss h]
      have := bitBounds (S.pureReturn p i ∧ i≠j ∧ S.P (p+i-j))
      have := bitBounds (S.pureReturn p i ∧ i≠j ∧ S.P (p+i-j) ∧ p+i-j≠S.F-p)
      omega)
  have occ := (S.pureCriterion t.atoms t.nd hp mi).2.mp pure
  unfold NS.occ num at occ
  rw [totSub,totAdd,totMul,totMul,totMul,occ] at b
  have one := pointIndicator t.nd i
  rw [hit mi] at one
  simp only [inp,num] at *
  omega

end
end P20.NS
