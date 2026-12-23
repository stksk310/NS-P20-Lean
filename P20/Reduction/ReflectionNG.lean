module

public import P20.Reduction.Defects

@[expose] public section

namespace P20.NS
variable (S : NS) {η θ n m c k g x : Int}

theorem doubleGap (t : S.AlignedNG c k g η θ n m) :
    (¬ S.mem x ∧ ¬ S.mem (η-x)) ↔
    (S.PF x ∧ S.PF (η-x)) ∨ (S.mem (θ-x) ∧ S.mem (θ-(η-x))) := by
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨p,hp,u⟩ := S.gapLift h
    obtain ⟨q,hq,v⟩ := S.gapLift k
    have a := S.pos u
    have b := S.pos v
    by_cases l : 0<p+q-η
    · have d : S.Defect η p q := ⟨hp,hq,S.via (S.add u v) (by omega),l⟩
      obtain ⟨i,j⟩ := (S.soleDefect t).mp d
      subst p
      subst q
      exact .inr ⟨u,v⟩
    · have i : p=x := by omega
      have j : q=η-x := by omega
      exact .inl ⟨i ▸ hp,j ▸ hq⟩
  · rintro (⟨h,k⟩|⟨h,k⟩)
    · exact ⟨h.1,k.1⟩
    · exact ⟨fun w => t.ht.1 (S.via (S.add h w) (by omega)),
        fun w => t.ht.1 (S.via (S.add k w) (by omega))⟩

theorem gapChain (t : S.AlignedNG c k g η θ n m) :
    ∃ L : Nat, 2≤L ∧ S.F+c+n=mult m (L+1) ∧
      ∀ x, (¬ S.mem x ∧ ¬ S.mem (η-x)) ↔
        (S.PF x ∧ S.PF (η-x)) ∨ (∃ j : Nat, j<L ∧ x=θ-mult m j) := by
  obtain ⟨L,low,e,ar⟩ := S.shiftPower t
  refine ⟨L,low,e,fun x => ?_⟩
  rw [S.doubleGap t]
  have := t.first
  have := t.second
  constructor
  · rintro (h|⟨u,v⟩)
    · exact .inl h
    · have w := ar _ u
      rw [S.shiftedGap t u] at w
      obtain ⟨j,l,r⟩ := w.mp (S.via v (by omega))
      exact .inr ⟨j,l,by omega⟩
  · rintro (h|⟨j,l,r⟩)
    · exact .inl h
    · have u : S.mem (θ-x) := S.via (S.mult_mem t.hm.1 j) (by omega)
      have w := ar _ u
      rw [S.shiftedGap t u] at w
      exact .inr ⟨u,S.via (w.mpr ⟨j,l,by omega⟩) (by omega)⟩

theorem chainInterior (t : S.AlignedNG c k g η θ n m) (u : S.mem (θ-x))
    (h : S.PF x) : x=θ := by
  apply Classical.byContradiction
  intro d
  exact S.excludes h t.ht d u

theorem externalReflection (t : S.AlignedNG c k g η θ n m) (p i j : Int) :
    S.Uses (p+i) j ↔ ¬ S.Uses (η-p+j) i ∧
      ¬ (S.PF (p+i-j) ∧ S.PF (η-p+j-i)) ∧
      ¬ (S.mem (θ-(p+i-j)) ∧ S.mem (θ-(η-p+j-i))) := by
  unfold Uses
  rw [show η-p+j-i=η-(p+i-j) by omega]
  constructor
  · intro h
    refine ⟨fun r => t.he.1 (S.via (S.add h r) (by omega)),fun r => r.1.1 h,?_⟩
    exact fun r => ((S.doubleGap t).mpr (.inr r)).1 h
  · rintro ⟨a,b,c⟩
    apply Classical.byContradiction
    intro d
    exact ((S.doubleGap t).mp ⟨d,a⟩).elim b c
end P20.NS
