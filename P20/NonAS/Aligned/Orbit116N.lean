module

public import P20.NonAS.Aligned.Stair116N

@[expose] public section

namespace P20.NS
variable (S : NS) {c k g η θ n m : Int}

/-! The aligned obligation is equivalent to: the external PF numbers form one
reflection orbit `{p, η-p}`. -/

/-- If all externals lie in one reflection orbit, the type is at most four. -/
theorem orbitBound (orb : ∀ p q, S.ExternalNG g p → S.ExternalNG g q → q=p ∨ q=η-p) : S.Bound 4 := by
  have cover : ∃ p, ∀ q, S.ExternalNG g q → q=p ∨ q=η-p := by
    by_cases ex : ∃ p, S.ExternalNG g p
    · obtain ⟨p,h⟩ := ex
      exact ⟨p,fun q j => orb p q h j⟩
    · exact ⟨0,fun q j => (ex ⟨q,j⟩).elim⟩
  obtain ⟨p,h⟩ := cover
  intro l nd all
  apply subLength l [S.F,g,p,η-p] nd
  intro q mem
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  by_cases a : q=S.F
  · exact .inl a
  by_cases b : q=g
  · exact .inr (.inl b)
  exact .inr (.inr (h q ⟨⟨all q mem,a⟩,b⟩))

/-- Five distinct PF numbers from two externals in different reflection orbits. -/
theorem fiveOfOrbits (t : S.AlignedNG c k g η θ n m) {p q : Int}
    (hp : S.ExternalNG g p) (hq : S.ExternalNG g q) (n1 : q≠p) (n2 : q≠η-p)
    (fix : p≠η-p) : ¬ S.Bound 4 := by
  intro b
  have r := (S.reflectExternal t hp).1
  have hF := S.lastPF
  have := t.label.2
  have h := b [S.F,g,p,q,η-p] (by
    have := hp.1.2; have := hp.2; have := hq.1.2; have := hq.2; have := r.1.2; have := r.2
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,
      not_or,and_true,not_false_eq_true]
    omega) (by
    intro x mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with e|e|e|e|e <;> subst x
    · exact hF
    · exact t.label.1
    · exact hp.1.1
    · exact hq.1.1
    · exact r.1.1)
  simp at h

/-- Conversely, a type bound of four forces a single reflection orbit. -/
theorem boundOrbit (t : S.AlignedNG c k g η θ n m) (b : S.Bound 4)
    {p q : Int} (hp : S.ExternalNG g p) (hq : S.ExternalNG g q) : q=p ∨ q=η-p := by
  apply Classical.byContradiction
  intro no
  obtain ⟨n1,n2⟩ := not_or.mp no
  by_cases fix : p=η-p
  · exact S.fiveOfOrbits t hq hp (Ne.symm n1) (by omega) (by omega) b
  · exact S.fiveOfOrbits t hp hq n1 n2 fix b

/-- The sharpened aligned obligation. -/
def AlignedOrbit116N := ∀ T : NS, T.Five → T.NG → ∀ c k g η θ n m,
  T.AlignedNG c k g η θ n m →
  (∀ p, T.ExternalNG g p → ¬ (T.Missing p ∧ T.Missing (η-p))) →
  ∀ p q, T.ExternalNG g p → T.ExternalNG g q → q=p ∨ q=η-p

theorem alignedOrbitEquiv116N : AlignedOrbit116N ↔ AlignedVisible107 := by
  constructor
  · intro o T five ng c k g η θ n m t v
    exact T.orbitBound (o T five ng c k g η θ n m t v)
  · intro a T five ng c k g η θ n m t v p q hp hq
    exact T.boundOrbit t (a T five ng c k g η θ n m t v) hp hq
end P20.NS
