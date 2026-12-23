module

public import P20.Reduction.Packet

@[expose] public section

namespace P20.NS
variable (S : NS) {K a b g c k p r : Int}

theorem unusedIff (rows : S.Admissible K) (m : S.mem K) (ha : S.Atom a) :
    ¬ S.Uses K a ↔ S.PF (K-a) := by
  refine ⟨?_,fun h => h.1⟩
  intro no
  obtain ⟨q,hq,d⟩ := S.gapLift no
  have split := ha.2.2 _ _ (rows q hq) d (by omega)
  have ne : K≠q := fun e => hq.1 (e ▸ m)
  rw [show K-a=q by omega]
  exact hq

theorem packetSupport (t : S.PacketNG c k g) (hr : S.Atom r) :
    S.Uses (S.F+c) r ↔ r≠c ∧ r≠k := by
  have e := t.eq
  have m := S.lastPF.2 _ t.left.1 t.left.2.1
  constructor
  · intro w
    unfold Uses at w
    constructor
    · intro h; rw [show S.F+c-r=S.F by omega] at w; exact S.gap w
    · intro h; rw [show S.F+c-r=g by omega] at w; exact t.label.1.1 w
  · intro d
    apply Classical.byContradiction
    intro no
    exact (t.exactRows r hr ((S.unusedIff t.rows m hr).mp no)).elim d.1 d.2

theorem externalBlocked (t : S.PacketNG c k g) (hp : S.ExternalNG g p)
    (hr : S.Atom r) (use : S.Uses (S.F+c-p) r) : ¬ S.Admissible (r+p) := by
  intro row
  have e := row _ S.lastPF
  have pos := S.pos e
  have l := S.pos use
  have split := t.left.2.2 _ _ e use (by omega)
  have n : r+p-S.F≠0 := by
    intro h
    apply S.excludes hp.1.1 S.lastPF hp.1.2
    rw [show S.F-p=r by omega]; exact hr.1
  apply (t.packet p hp).2.2
  rw [show S.F+c-p=r by omega]; exact hr

def UniformNG (c k η : Int) :=
  ∀ r, S.Atom r → r≠c → r≠k → S.Admissible (r+η)

theorem residualLabel (t : S.PacketNG c k g) (hp : S.PF p)
    (u : S.UniformNG c k p) : p=S.F ∨ p=g := by
  by_cases e : p=S.F
  · exact .inl e
  by_cases d : p=g
  · exact .inr d
  have h : S.ExternalNG g p := ⟨⟨hp,e⟩,d⟩
  obtain ⟨m,pos,_⟩ := t.packet p h
  obtain ⟨r,hr,w⟩ := S.pickDivisor m pos
  obtain ⟨rc,rk,_⟩ := t.deletion _ h _ hr w
  exact (S.externalBlocked t h hr w (u r hr rc rk)).elim

theorem uniformReturn (t : S.PacketNG c k g) (hp : S.ExternalNG g p)
    {η θ n m : Int} (he : S.PF η) (ht : S.PF θ)
    (x : η+n=S.F+c) (y : θ+m=S.F+c) (ne : p≠η)
    (u : S.UniformNG c k η) (pair : (n=c ∧ m=k) ∨ (n=k ∧ m=c)) :
    S.PF (η-p) := by
  refine (S.pfAtoms _).mpr ⟨S.excludes hp.1.1 he ne,?_⟩
  intro z hz
  by_cases a : z=n
  · rw [show η-p+z=S.F+c-p by omega]
    exact t.rows _ hp.1.1
  by_cases b : z=m
  · obtain ⟨s,pos,_⟩ := t.packet p hp
    obtain ⟨r,hr,w⟩ := S.pickDivisor s pos
    obtain ⟨rc,rk,_⟩ := t.deletion _ hp _ hr w
    have d := S.add w (u r hr rc rk _ ht)
    rw [show S.F+c-p-r+(r+η-θ)=η-p+z by omega] at d
    exact d
  rw [show η-p+z=z+η-p by omega]
  exact u z hz (by omega) (by omega) _ hp.1.1

theorem uniformReflect (t : S.PacketNG c k g) (hp : S.ExternalNG g p)
    {η : Int} (he : S.PF η) (u : S.UniformNG c k η) : S.ExternalNG g (η-p) := by
  have pos := S.pfPositive hp.1.1
  have hi := S.upper he
  have gg := S.upper t.label.1
  have d := t.label.2
  have e := t.eq
  have f := hp.1.2
  have j := hp.2
  rcases S.residualLabel t he u with a|a
  · subst η
    have h := fun {z} (hz : S.ExternalNG g z) =>
      S.uniformReturn t hz he t.label.1 rfl e.symm hz.1.2 u (.inl ⟨rfl,rfl⟩)
    refine ⟨⟨h hp,by omega⟩,?_⟩
    intro eq
    apply t.fail
    intro z hz
    by_cases b : z=S.F
    · rw [show k+S.F-z=k by omega]; exact t.right.1
    by_cases l : z=g
    · rw [show k+S.F-z=p+k by omega]; exact hp.1.1.2 _ t.right.1 t.right.2.1
    rw [show k+S.F-z=S.F-z+k by omega]
    exact (h (z:=z) ⟨⟨hz,b⟩,l⟩).2 _ t.right.1 t.right.2.1
  · subst η
    exact ⟨⟨S.uniformReturn t hp he S.lastPF e.symm rfl j u (.inr ⟨rfl,rfl⟩),
      by omega⟩,by omega⟩
end P20.NS
