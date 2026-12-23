module

public import P20.Reduction.Triangle

@[expose] public section

namespace P20.NS
noncomputable section
variable (S : NS) {p : Int} {g : List Int}

def CommonArrow (g : List Int) (p : Int) :=
  ∃ a∈g, ∃ b∈g, a≠b ∧ S.Uses (p+a) b ∧ S.Uses (S.F-p+a) b ∧
    ¬ S.Uses (p+b) a ∧ ¬ S.Uses (S.F-p+b) a ∧ S.mem (S.F+2*a-2*b)

theorem missingArrow (asym : S.AS) (atoms : ∀ a, a∈g ↔ S.Atom a)
    (nd : g.Nodup) (len : g.length=5) (hp : S.P p) (reg : S.RegularPair g p) :
    S.CommonArrow g p := by
  obtain ⟨m,n⟩ := (S.missingIff asym atoms nd len hp).mpr reg
  obtain ⟨a,ha,b,hb,u,v⟩ := S.missingAsymmetric asym atoms nd len hp m n
  have ne : a≠b := by intro e; subst b; exact v u
  have w : S.Uses (S.F-p+a) b := by
    apply Classical.byContradiction
    intro z
    exact v ((reg.2 _ hb _ ha (Ne.symm ne)).mpr z)
  exact ⟨a,ha,b,hb,ne,u,w,v,(reg.2 _ ha _ hb ne).mp u,S.via (S.add u w) (by omega)⟩

theorem visibleOrArrow (asym : S.AS) (atoms : ∀ a, a∈g ↔ S.Atom a)
    (nd : g.Nodup) (len : g.length=5) (hp : S.P p) :
    (∃ z∈g, ∃ h, S.Entry p h z ∨ S.Entry (S.F-p) h z) ∨
    (S.RegularPair g p ∧ S.CommonArrow g p) := by
  by_cases h : ∃ z∈g, ∃ h, S.Entry p h z ∨ S.Entry (S.F-p) h z
  · exact .inl h
  have reg := (S.missingIff asym atoms nd len hp).mp
    ⟨fun z hz i u => h ⟨z,(atoms _).mpr hz,i,.inl u⟩,
     fun z hz i u => h ⟨z,(atoms _).mpr hz,i,.inr u⟩⟩
  exact .inr ⟨reg,S.missingArrow asym atoms nd len hp reg⟩

structure LargeAS (l g : List Int) : Prop where
  asym : S.AS
  complete : S.Complete l
  atoms : ∀ z, z∈g ↔ S.Atom z
  nd : g.Nodup
  len : g.length=5
  big : 5≤l.length
  no : ∀ y x, S.Atom y → S.Atom x → ¬ S.P (y-x)

def DirectedCase := ∀ S : NS, ∀ l g, S.LargeAS l g → ∀ p∈l,
  S.RegularPair g p → S.CommonArrow g p → False

def VisibleCase := ∀ S : NS, ∀ l g, S.LargeAS l g →
  (∀ p∈l, S.Low p → 1≤S.seen g p) →
  (∀ p∈l, S.Mid p → ∃ z∈g, S.CenterAt z) → S.Config l g

theorem as106 (d : DirectedCase) (v : VisibleCase) : P20.ASBranch := by
  apply frontierAS
  intro T a l g hl atoms nd len big no
  have t : T.LargeAS l g := ⟨a,hl,atoms,nd,len,big,no⟩
  have seen (p) (hp : p∈l) := (T.visibleOrArrow a atoms nd len ((hl.2 _).mp hp)).resolve_right
    (fun q => d T l g t p hp q.1 q.2)
  apply v T l g t
  · intro p hp low
    obtain ⟨z,hz,h,e⟩ := seen p hp
    have w : T.Counted p z := ⟨low,e.imp (fun r => ⟨h,r⟩) (fun r => ⟨h,r⟩)⟩
    exact (numPos nd).mpr ⟨z,hz,w⟩
  · intro p hp mid
    obtain ⟨z,hz,h,e⟩ := seen p hp
    have m := mid
    unfold Mid at m
    rw [show T.F-p=p by omega] at e
    exact ⟨z,hz,p,h,mid,e.elim id id⟩

def AlignedCase := ∀ S : NS, S.Five → S.NG → ∀ c k g η θ n m,
  S.AlignedNG c k g η θ n m → S.Bound 4

def ExchangeCase := ∀ S : NS, S.Five → S.NG → ∀ c k g,
  S.PacketNG c k g → (∀ η, S.PF η → ¬ S.UniformNG c k η) →
  ∀ a b r, S.Atom a → S.Atom b → S.Atom r → a≠b → a≠c → a≠k → b≠c → b≠k →
    r≠a → r≠b → S.Uses (a+b) r → S.Bound 4

theorem ng106 : P20.NonASBranch ↔ AlignedCase ∧ ExchangeCase := by
  rw [packetEquiv]
  constructor
  · intro h
    exact ⟨fun T f n c k g _ _ _ _ t => h T f n c k g t.toPacketNG,
      fun T f n c k g t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h T f n c k g t⟩
  rintro ⟨u,v⟩ T f n c k g t
  apply Classical.byContradiction
  intro big
  have none : ∀ η, T.PF η → ¬ T.UniformNG c k η := by
    intro η h y
    obtain ⟨θ,i,j,w⟩ := T.alignChoice t h y
    exact big (u T f n c k g η θ i j w)
  rcases T.packetSplit t n f big with ⟨η,θ,i,j,w⟩|⟨a,b,r,x,y,z,ab,ac,ak,bc,bk,ra,rb,w⟩
  · exact big (u T f n c k g η θ i j w)
  · exact big (v T f n c k g t none a b r x y z ab ac ak bc bk ra rb w)

theorem sufficient106 (d : DirectedCase) (v : VisibleCase)
    (a : AlignedCase) (e : ExchangeCase) : P20.Goal :=
  P20.reduction.mpr ⟨as106 d v,ng106.mpr ⟨a,e⟩⟩
end
end P20.NS
