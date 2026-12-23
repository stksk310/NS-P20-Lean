module

public import P20.Rectangle.Flat.Common113

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z v A a b c x d : Int}

theorem commonSupport113 (t : S.LargeAS l g) (vis : S.Visible107 l g) (nc : S.NoCross)
    (f : S.Triad113 a b c x d A) (n : S.inp g A=3) :
    (∃ y, S.Atom y ∧ y≠d ∧ S.Single (S.F-A+d) y) ∨
    ∃ i j, (i=a ∨ i=b ∨ i=c) ∧ (j=a ∨ j=b ∨ j=c) ∧ i≠j ∧
      S.Both i j (S.F-A+d) ∧ S.Both i j (S.F-A+d+i) ∧ S.Both i j (S.F-A+d+j) := by
  obtain ⟨m,pos,no⟩ := S.common113 t f
  obtain ⟨y,hy,uy⟩ := S.anyUse m pos
  by_cases one : S.Single (S.F-A+d) y
  · exact .inl ⟨y,hy,fun h => no (h ▸ uy),one⟩
  right
  obtain ⟨z,hz,uz,zy⟩ : ∃ z, S.Atom z ∧ S.Uses (S.F-A+d) z ∧ z≠y := by
    apply Classical.byContradiction
    intro h
    exact one (fun z hz uz => Classical.byContradiction fun n => h ⟨z,hz,uz,n⟩)
  obtain ⟨i,j,ei,ej,ne,li,lj⟩ := S.lightPair113 t vis nc f n
  let W := S.F-A+d
  have aux (r) (hr : r=a ∨ r=b ∨ r=c) (le : S.occ g (W+r)≤2) :
      (r=y ∨ r=z) ∧ S.Both y z (W+r) := by
    have ar : S.Atom r := by
      rcases hr with h|h|h
      · exact h.symm ▸ f.ha
      · exact h.symm ▸ f.hx
      exact h.symm ▸ f.hi
    have dy := S.usesMore (v:=W+r) uy (by exact S.via ar.1 (by unfold W;omega))
    have dz := S.usesMore (v:=W+r) uz (by exact S.via ar.1 (by unfold W;omega))
    have both : S.Both y z (W+r) := by
      intro u hu
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      constructor
      · intro use
        by_cases a0 : u=y
        · exact .inl a0
        by_cases b0 : u=z
        · exact .inr b0
        have := S.occThree113 t hu hy hz use dy dz a0 (Ne.symm zy) b0
        omega
      rintro (rfl|rfl) <;> assumption
    have ir := (both r ar).mp (by simpa [Uses,W] using m)
    exact ⟨by simpa using ir,both⟩
  obtain ⟨ri,bi⟩ := aux i ei li
  obtain ⟨rj,bj⟩ := aux j ej lj
  have bw : S.Both y z W := by
    have ai : S.Atom i := by
      rcases ri with rfl|rfl <;> assumption
    intro u hu
    constructor
    · exact fun uu => (bi u hu).mp (S.usesMore uu (by exact S.via ai.1 (by omega)))
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl) <;> assumption
  rcases ri with rfl|rfl <;> rcases rj with h|h <;> subst j <;> first
    | exact (ne rfl).elim
    | exact ⟨_,_,ei,ej,ne,bw,bi,bj⟩
    | exact ⟨_,_,ej,ei,Ne.symm ne,bw,bj,bi⟩

end
end P20.NS
