module

public import P20.Reduction.Close106

@[expose] public section

namespace P20.NS
variable (S : NS) {p q s K η θ n m c k g : Int}

/-- Positive differences between a sum of two genuine PF and a given label. -/
def Defect (η p q : Int) := S.PF p ∧ S.PF q ∧ S.mem (p+q-η) ∧ 0<p+q-η

theorem gapCriterion : S.Admissible K ↔ ∀ x, ¬S.mem x → S.mem (K-x) := by
  constructor
  · intro h x gap
    obtain ⟨p,hp,w⟩ := S.gapLift gap
    exact S.via (S.add (h p hp) w) (by omega)
  · intro h p hp
    exact h p hp.1

theorem failedCriterion : ¬S.Admissible K ↔ ∃ p q, S.PF p ∧ S.PF q ∧ S.mem (p+q-K) := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    intro p hp
    apply Classical.byContradiction
    intro gap
    obtain ⟨q,hq,w⟩ := S.gapLift gap
    exact no ⟨p,q,hp,hq,S.via w (by omega)⟩
  · rintro ⟨p,q,hp,hq,w⟩ h
    exact hq.1 (S.via (S.add w (h p hp)) (by omega))

theorem failedPositive (hs : S.mem s) (pos : 0<s) :
    ¬ S.Admissible (s+η) ↔ ∃ p q, S.Defect η p q ∧ S.mem (p+q-η-s) := by
  rw [S.failedCriterion]
  constructor
  · rintro ⟨p,q,hp,hq,w⟩
    have := S.pos w
    exact ⟨p,q,⟨hp,hq,S.via (S.add w hs) (by omega),by omega⟩,S.via w (by omega)⟩
  · rintro ⟨p,q,h,w⟩
    exact ⟨p,q,h.1,h.2.1,S.via w (by omega)⟩

theorem noDefects : S.AS ↔ ∀ p q, ¬S.Defect S.F p q := by
  rw [S.allLast]
  constructor
  · intro rows p q h
    obtain ⟨a,ha,u⟩ := S.pickDivisor h.2.2.1 h.2.2.2
    exact (S.failedPositive ha.1 ha.2.1).mpr ⟨p,q,h,u⟩ (rows _ ha)
  · intro no a ha
    apply Classical.byContradiction
    intro h
    obtain ⟨p,q,u,_⟩ := (S.failedPositive ha.1 ha.2.1).mp h
    exact no _ _ u

theorem defectLabel (t : S.AlignedNG c k g η θ n m) (h : S.Defect η p q) : p=θ := by
  have o := t.order
  have hp := h.1
  have hq := h.2.1
  have w := h.2.2.1
  have pos := h.2.2.2
  have d : p≠η := by
    intro e
    exact hq.1 (S.via w (by omega))
  apply Classical.byContradiction
  intro ne
  have x : S.ExternalNG g p := ⟨⟨hp,by omega⟩,by omega⟩
  have y := S.uniformReflect t.toPacketNG x t.he t.shared
  exact hq.1 (S.via (y.1.1.2 _ w pos) (by omega))

theorem soleDefect (t : S.AlignedNG c k g η θ n m) :
    S.Defect η p q ↔ p=θ ∧ q=θ := by
  constructor
  · intro h
    have swap : S.Defect η q p :=
      ⟨h.2.1,h.1,S.via h.2.2.1 (by omega),by have := h.2.2.2; omega⟩
    exact ⟨S.defectLabel t h,S.defectLabel t swap⟩
  · rintro ⟨e,f⟩
    have := t.first
    have := t.second
    have pos := S.shiftPositive t
    exact ⟨e.symm ▸ t.ht,f.symm ▸ t.ht,S.via (S.lastShift t).1 (by omega),by omega⟩

theorem forbiddenInterval (t : S.AlignedNG c k g η θ n m) :
    ∃ L : Nat, 2≤L ∧ S.F+c+n=mult m (L+1) ∧
      ∀ s, S.mem s → 0<s → (¬ S.Admissible (s+η) ↔ ∃ j : Nat, j<L ∧ s=mult m j) := by
  obtain ⟨L,low,e,ar⟩ := S.shiftPower t
  refine ⟨L,low,e,?_⟩
  intro s hs pos
  rw [← ar s hs,S.shiftedGap t hs,S.failedPositive hs pos]
  have := t.first
  have := t.second
  constructor
  · rintro ⟨p,q,h,w⟩
    obtain ⟨d,f⟩ := (S.soleDefect t).mp h
    exact S.via w (by omega)
  · intro w
    exact ⟨θ,θ,(S.soleDefect t).mpr ⟨rfl,rfl⟩,S.via w (by omega)⟩

theorem uniformIffSingle (t : S.PacketNG c k g) (he : S.PF η)
    (pair : (η=S.F ∧ θ=g ∧ m=k) ∨ (η=g ∧ θ=S.F ∧ m=c)) :
    S.UniformNG c k η ↔ (∀ p q, S.Defect η p q ↔ p=θ ∧ q=θ) ∧ S.Single (θ+θ-η) m := by
  constructor
  · intro h
    obtain ⟨y,i,j,a⟩ := S.alignChoice t he h
    have o := a.order
    have ne := t.label.2
    have eq : y=θ := by omega
    have f : j=m := by omega
    subst y
    subst j
    have e := a.first
    have b := a.second
    refine ⟨fun _ _ => S.soleDefect a,?_⟩
    rw [show θ+θ-η=θ+i-m by omega]
    exact (S.lastShift a).2
  · rintro ⟨only,single⟩ r hr rc rk
    apply Classical.byContradiction
    intro no
    obtain ⟨p,q,d,w⟩ := (S.failedPositive hr.1 hr.2.1).mp no
    obtain ⟨a,b⟩ := (only p q).mp d
    have z := single r hr (S.via w (by omega))
    omega
end P20.NS
