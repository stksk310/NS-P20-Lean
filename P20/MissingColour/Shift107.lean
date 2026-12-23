module

public import P20.MissingColour.Extra107

@[expose] public section

namespace P20.NS
variable (S : NS) {c k g η θ n m p z : Int}

theorem alignedTransfer (t : S.AlignedNG c k g η θ n m)
    (hp : S.ExternalNG g p) (hz : S.Atom z) (ne : p+n≠z)
    (h : S.Uses (p+n) z) : S.Uses (p+m) z := by
  obtain ⟨L,_,_,e⟩ := S.shiftPower t
  apply Classical.byContradiction
  intro no
  obtain ⟨j,_,eq⟩ := (e _ h).mp (fun w => no (S.via w (by omega)))
  cases j with
  | zero => rw [zeroMult] at eq; omega
  | succ j =>
    rw [nextMult] at eq
    have r := S.onlyTop t hp.1.1 (S.via (S.add hz.1 (S.mult_mem t.hm.1 j)) (by omega))
    have := hp.1.2
    have := hp.2
    rcases t.order with a|a <;> omega

theorem alignedNoWheel (t : S.AlignedNG c k g η θ n m)
    (hp : S.ExternalNG g p) (cycle : S.CyclicMid p) : False := by
  obtain ⟨x,w⟩ := S.wheelOfCycle cycle
  obtain ⟨i,rfl⟩ := w.all n t.hn
  obtain ⟨j,rfl⟩ := w.all m t.hm
  have f (r : Ix5) (h : r=i+1 ∨ r=i+2) : r=j+1 ∨ r=j+2 := by
    have u := (w.row i _ (w.atom r)).mpr (by simp;exact h.imp (congrArg x) (congrArg x))
    have d : p+x i≠x r := by
      intro eq
      have b (s : Ix5) (v : s=i+1 ∨ s=i+2) : r=s := by
        have use := (w.row i _ (w.atom s)).mpr (by simp;exact v.imp (congrArg x) (congrArg x))
        have := (w.atom r).2.2 _ _ (w.atom s).1 use (by omega)
        have := (w.atom s).2.1
        exact w.inj _ _ (by omega)
      have := b (i+1) (.inl rfl)
      have := b (i+2) (.inr rfl)
      exact ((by decide : ∀ i : Ix5, i+1≠i+2) i) (by exact (b (i+1) (.inl rfl)).symm.trans (b (i+2) (.inr rfl)))
    have n := (w.row j _ (w.atom r)).mp (S.alignedTransfer t hp (w.atom r) d u)
    simp at n
    exact n.imp (w.inj _ _) (w.inj _ _)
  have a := f (i+1) (.inl rfl)
  have b := f (i+2) (.inr rfl)
  have eq := (by decide : ∀ i j : Ix5, (i+1=j+1 ∨ i+1=j+2) →
    (i+2=j+1 ∨ i+2=j+2) → i=j) i j a b
  subst j
  have := t.lt
  rcases t.order with o|o <;> omega

theorem alignedSeen (five : S.Five) (t : S.AlignedNG c k g η θ n m)
    (hp : S.ExternalNG g p) : ¬ (S.Missing p ∧ S.Missing (η-p)) :=
  fun h => S.alignedNoWheel t hp (S.alignedEqual five t hp h.1 h.2).2

def AlignedVisible107 := ∀ T : NS, T.Five → T.NG → ∀ c k g η θ n m,
  T.AlignedNG c k g η θ n m →
  (∀ p, T.ExternalNG g p → ¬ (T.Missing p ∧ T.Missing (η-p))) → T.Bound 4

theorem sufficientShift107 (v : TablesCase107) (a : AlignedVisible107) (e : ExchangeCase) :
    P20.Goal :=
  sufficientTables107 v (fun T five ng c k g η θ n m t =>
    a T five ng c k g η θ n m t (fun _ => T.alignedSeen five t)) e
end P20.NS
