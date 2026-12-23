module

public import P20.MissingColour.Tables107

@[expose] public section

namespace P20.NS
variable (S : NS) {l g : List Int} {p q : Int}

theorem chartGap (t : S.Chart g p q) (n : g.length=5) : p=q ∧ S.CyclicMid p := by
  obtain ⟨a,ha,b,hb,d,u,_,v,_⟩ := S.sharedGapArrow t.gap t.atoms t.nd n t.reg t.hp
  obtain ⟨i,j,k,r,h⟩ := S.initialChart t ⟨g,t.nd,n,t.atoms⟩
    ((t.atoms _).mp ha) ((t.atoms _).mp hb) d u
  exact S.chartMid t r (hit u) h (miss v)

theorem gapMid (atoms : ∀ z, z∈g ↔ S.Atom z) (nd : g.Nodup) (n : g.length=5)
    (hp : S.P p) (hq : S.P q) (gap : ¬ S.mem (p+q))
    (u : S.Missing p) (v : S.Missing q) : p=q ∧ S.CyclicMid p :=
  S.chartGap ⟨nd,atoms,hp.1,hq.1,gap,(S.gapRegularIff gap atoms nd n hp hq).mp ⟨u,v⟩⟩ n

theorem missingEquality (five : S.Five) (asym : S.AS) (hp : S.P p)
    (u : S.Missing p) (v : S.Missing (S.F-p)) : S.Mid p ∧ S.CyclicMid p := by
  obtain ⟨g,nd,n,atoms⟩ := five
  have e := S.gapMid atoms nd n hp (S.reflect asym hp)
    (by rw [show p+(S.F-p)=S.F by omega]; exact S.gap) u v
  exact ⟨by unfold Mid; have := e.1; omega,e.2⟩

theorem nonmidSeen (atoms : ∀ z, z∈g ↔ S.Atom z) (nd : g.Nodup) (n : g.length=5)
    (asym : S.AS) (hp : S.P p) (low : S.Low p) : 1≤S.seen g p := by
  apply Int.le_of_not_gt
  intro h
  have no : ∀ z, S.Atom z → ¬S.Counted p z :=
    fun z hz m => (by have a : 0<S.seen g p := (numPos nd).mpr ⟨z,(atoms _).mpr hz,m⟩; omega)
  have e := (S.missingEquality ⟨g,nd,n,atoms⟩ asym hp
    (fun z hz i u => no z hz ⟨low,.inl ⟨i,u⟩⟩)
    (fun z hz i u => no z hz ⟨low,.inr ⟨i,u⟩⟩)).1
  unfold Low at low
  unfold Mid at e
  omega

theorem alignedEqual {c k b η θ n m : Int} (five : S.Five) (t : S.AlignedNG c k b η θ n m)
    (hp : S.ExternalNG b p) (u : S.Missing p) (v : S.Missing (η-p)) :
    p+p=η ∧ S.CyclicMid p := by
  obtain ⟨g,nd,len,atoms⟩ := five
  have hq := S.uniformReflect t.toPacketNG hp t.he t.shared
  have e := S.gapMid atoms nd len hp.1 hq.1
    (by rw [show p+(η-p)=η by omega]; exact t.he.1) u v
  exact ⟨by have := e.1; omega,e.2⟩

def CyclicBound := ∀ S : NS, S.Five → S.AS → ∀ p, S.P p → S.Mid p →
  S.CyclicMid p → S.Bound 5

theorem cyclicDirected (h : CyclicBound) : DirectedCase := by
  intro T l g a p hp reg _
  have five : T.Five := ⟨g,a.nd,a.len,a.atoms⟩
  have t := (a.complete.2 _).mp hp
  obtain ⟨u,v⟩ := (T.missingIff a.asym a.atoms a.nd a.len t).mpr reg
  obtain ⟨m,c⟩ := T.missingEquality five a.asym t u v
  have nd : (T.F::l).Nodup := List.nodup_cons.mpr
    ⟨fun z => ((a.complete.2 _).mp z).2 rfl,a.complete.1⟩
  have r := h T five a.asym p t m c _ nd (by
    intro z hz
    rcases List.mem_cons.mp hz with e|e
    · exact e.symm ▸ T.lastPF
    · exact ((a.complete.2 z).mp e).1)
  have := a.big
  simp only [List.length_cons] at r
  omega

theorem directedIff : DirectedCase ↔ CyclicBound := by
  refine ⟨?_,cyclicDirected⟩
  intro h T five asym p hp mid c
  obtain ⟨g,ng,n,atoms⟩ := five
  obtain ⟨l,hl⟩ := T.pfList
  apply T.weightedBound asym hl atoms ng n
  intro big
  have a : T.LargeAS l g := ⟨asym,hl,atoms,ng,n,big,fun _ _ => T.noUnit ⟨g,ng,n,atoms⟩ asym hl big⟩
  obtain ⟨b,x,i,j,k,f,r0,r1,r2,r3,r4⟩ := c
  have nd := f.nd
  simp at nd
  have deny (s u v : Int) (hu : T.Atom u) (hv : T.Atom v) (ne : u≠v)
      (r : T.Both u v s) (z) : ¬ T.Single s z := by
    intro only
    have := only _ hu ((r _ hu).mpr (by simp))
    have := only _ hv ((r _ hv).mpr (by simp))
    omega
  have no : T.Missing p := by
    intro z _ i' e
    have w := e.2.2
    rcases f.gen _ e.2.1 with d|d|d|d|d <;> subst i'
    · exact deny _ _ _ f.hj f.hk (by omega) r2 z w
    · exact deny _ _ _ f.hx f.hi (by omega) r0 z w
    · exact deny _ _ _ f.hi f.hj (by omega) r1 z w
    · exact deny _ _ _ f.ha f.hk (by omega) r3 z w
    · exact deny _ _ _ f.ha f.hx (by omega) r4 z w
  unfold Mid at mid
  have reg := (T.missingIff asym atoms ng n hp).mp ⟨no,by rw [show T.F-p=p by omega]; exact no⟩
  exact (h T l g a p ((hl.2 _).mpr hp) reg (T.missingArrow asym atoms ng n hp reg)).elim

theorem sufficient107 (mid : CyclicBound) (v : VisibleCase)
    (a : AlignedCase) (e : ExchangeCase) : P20.Goal :=
  sufficient106 (cyclicDirected mid) v a e
end P20.NS
