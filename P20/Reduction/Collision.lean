module

public import P20.Reduction.RowsNG

@[expose] public section

namespace P20.NS
variable (S : NS) {K p q a b c u v r : Int}

def OuterNG (K a b c p : Int) :=
  S.PF p ∧ p≠K-a ∧ p≠K-b ∧ p≠K-c

structure ThreeRows (K a b c u v : Int) : Prop where
  rows : S.Admissible K
  first : S.PF (K-a)
  second : S.PF (K-b)
  third : S.PF (K-c)
  inS : S.mem K
  cover : ∀ z, S.Atom z → z=a ∨ z=b ∨ z=c ∨ z=u ∨ z=v

theorem deleteRow (hp : S.PF p) (ha : S.PF (K-a)) (d : p≠K-a) :
    ¬ S.Uses (K-p) a := by
  unfold Uses
  rw [show K-p-a=K-a-p by omega]
  exact S.excludes hp ha d

theorem deleteReturn (ha : S.PF (K-a)) (w : S.Uses (K-p) r) :
    ¬ S.Uses (p+r) a := by
  intro t
  have h := S.add w t
  rw [show K-p-r+(p+r-a)=K-a by omega] at h
  exact ha.1 h

theorem outsideAxis (t : S.ThreeRows K a b c u v) (h : S.OuterNG K a b c p)
    (hr : S.Atom r) (w : S.Uses (K-p) r) : r=u ∨ r=v := by
  rcases t.cover r hr with e|e|e|e
  · exact (S.deleteRow h.1 t.first h.2.1 (e ▸ w)).elim
  · exact (S.deleteRow h.1 t.second h.2.2.1 (e ▸ w)).elim
  · exact (S.deleteRow h.1 t.third h.2.2.2 (e ▸ w)).elim
  · exact e

theorem outsidePick (t : S.ThreeRows K a b c u v) (h : S.OuterNG K a b c p) :
    ∃ r, S.Atom r ∧ S.Uses (K-p) r := by
  have m := t.rows p h.1
  have := S.pos m
  have ne : K≠p := fun e => h.1.1 (e ▸ t.inS)
  exact S.pickDivisor m (by omega)

theorem outsidePure (t : S.ThreeRows K a b c u v) (h : S.OuterNG K a b c p)
    (w : S.Uses (K-p) r) (other : ∀ z, z=u ∨ z=v → z≠r → z=q) :
    S.Single (p+r) q := by
  intro z hz l
  apply other
  · rcases t.cover z hz with e|e|e|e
    · exact (S.deleteReturn t.first w (e ▸ l)).elim
    · exact (S.deleteReturn t.second w (e ▸ l)).elim
    · exact (S.deleteReturn t.third w (e ▸ l)).elim
    · exact e
  · intro e
    unfold Uses at l
    rw [show p+r-z=p by omega] at l
    exact h.1.1 l

theorem axisUnique (t : S.ThreeRows K a b c u v) (h : S.OuterNG K a b c p)
    (j : S.OuterNG K a b c q) (hu : S.Atom u) (hv : S.Atom v)
    (w : S.Uses (K-p) u) (l : S.Uses (K-q) u) : p=q := by
  have other : ∀ z, z=u ∨ z=v → z≠u → z=v := by grind
  obtain ⟨m,e⟩ := S.onlyMult (h.1.2 _ hu.1 hu.2.1) (S.outsidePure t h w other)
  obtain ⟨n,f⟩ := S.onlyMult (j.1.2 _ hu.1 hu.2.1) (S.outsidePure t j l other)
  apply Classical.byContradiction
  intro d
  rcases Nat.le_total m n with mn|nm
  · apply S.excludes h.1 j.1 d
    rw [show q-p=mult v n-mult v m by omega]; exact S.diffMult hv.1 mn
  · apply S.excludes j.1 h.1 (Ne.symm d)
    rw [show p-q=mult v m-mult v n by omega]; exact S.diffMult hv.1 nm

theorem axisAll (t : S.ThreeRows K a b c u v) (h : S.OuterNG K a b c p)
    (j : S.OuterNG K a b c q) (hu : S.Atom u) (hv : S.Atom v)
    (w : S.Uses (K-p) u) : p=q := by
  apply Classical.byContradiction
  intro d
  have no : ¬ S.Uses (K-q) u := fun l => d (S.axisUnique t h j hu hv w l)
  have sv : S.Single (K-q) v := by
    intro z hz l
    exact (S.outsideAxis t j hz l).resolve_left (fun e => no (e ▸ l))
  obtain ⟨n,f⟩ := S.onlyMult (t.rows _ j.1) sv
  obtain ⟨m,e⟩ := S.onlyMult (h.1.2 _ hu.1 hu.2.1)
    (S.outsidePure (q:=v) t h w (by grind))
  rcases Nat.lt_or_ge m n with mn|nm
  · apply no
    have r := S.add (S.usesDiff hv mn) (h.1.2 _ hv.1 hv.2.1)
    rw [show mult v n-mult v m-v+(p+v)=K-q-u by omega] at r
    exact r
  · have r := S.add w (S.diffMult hv.1 nm)
    rw [show K-p-u+(mult v m-mult v n)=q by omega] at r
    exact j.1.1 r

theorem threeBound (t : S.ThreeRows K a b c u v) (hu : S.Atom u) (hv : S.Atom v) :
    S.Bound 4 := by
  have cover : ∃ p, ∀ q, S.OuterNG K a b c q → q=p := by
    by_cases ex : ∃ p, S.OuterNG K a b c p
    · obtain ⟨p,h⟩ := ex
      refine ⟨p,fun q j => Eq.symm ?_⟩
      obtain ⟨r,hr,w⟩ := S.outsidePick t h
      rcases S.outsideAxis t h hr w with e|e
      · exact S.axisAll t h j hu hv (e ▸ w)
      · have t' : S.ThreeRows K a b c v u :=
          ⟨t.rows,t.first,t.second,t.third,t.inS,fun z hz => by have := t.cover z hz; grind⟩
        exact S.axisAll t' h j hv hu (e ▸ w)
    · exact ⟨0,fun q j => (ex ⟨q,j⟩).elim⟩
  obtain ⟨p,h⟩ := cover
  intro l nd all
  apply subLength l [K-a,K-b,K-c,p] nd
  intro q mem
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  have := all q mem
  by_cases o : S.OuterNG K a b c q
  · exact .inr (.inr (.inr (h q o)))
  unfold OuterNG at o
  grind
end P20.NS
