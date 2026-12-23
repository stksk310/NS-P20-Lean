module

public import P20.NonAS.Exchange.Path119

@[expose] public section

namespace P20.NS
variable (S : NS) {c k g a b d p q L x : Int}

/-! E10 §2.3 (PF-pair blockers and the two-gap rule), the singleton cap of
E10 §4.1, and the exchange setting `Ex119` with `ExchangeCase ⇐ exchange119`. -/

/-- E10 (2.1): a level is fully admissible iff no translate of it is a sum of
two PF numbers. -/
theorem blocker119 : S.Admissible L ↔
    ∀ z u v, S.mem z → S.PF u → S.PF v → L+z≠u+v := by
  constructor
  · intro row z u v hz hu hv e
    have := S.add (row v hv) hz
    exact hu.1 (S.via this (by omega))
  · intro no q hq
    apply Classical.byContradiction
    intro gap
    obtain ⟨v,hv,m⟩ := S.gapLift gap
    exact no _ _ _ m hq hv (by omega)

/-- E10 (2.2): two proved gaps `x` and `L-x` give a PF-pair blocker of `L`. -/
theorem twoGap119 (gx : ¬ S.mem x) (gy : ¬ S.mem (L-x)) :
    ∃ z u v, S.mem z ∧ S.PF u ∧ S.PF v ∧ L+z=u+v := by
  obtain ⟨u,hu,mu⟩ := S.gapLift gx
  obtain ⟨v,hv,mv⟩ := S.gapLift gy
  exact ⟨_,u,v,S.add mu mv,hu,hv,by omega⟩

theorem twoGapBlocked119 (gx : ¬ S.mem x) (gy : ¬ S.mem (L-x)) : ¬ S.Admissible L := by
  intro row
  obtain ⟨z,u,v,hz,hu,hv,e⟩ := S.twoGap119 gx gy
  exact (S.blocker119.mp row) z u v hz hu hv e

/-- E10 §4.1, singleton cap: a packet `X_p` using only `r` is a pure power
`u·r` with `u≥2`, the packet level contains exactly `u-1` copies of `r`, and
`u` is below the critical index of `r`. -/
theorem singletonCap119 (t : S.PacketNG c k g) (hp : S.ExternalNG g p) {r : Int} {n : Nat}
    (hr : S.Atom r) (sg : S.Single (S.F+c-p) r) (cr : S.Critical r n) :
    ∃ u : Nat, S.F+c-p=(u:Int)*r ∧ 2≤u ∧ S.mem (S.F+c-((u:Int)-1)*r) ∧
      ¬ S.mem (S.F+c-(u:Int)*r) ∧ u<n := by
  obtain ⟨m,pos,na⟩ := t.packet p hp
  obtain ⟨u,e⟩ := S.onlyMult m sg
  rw [multValue] at e
  have rp := hr.2.1
  have u1 : 1≤u := by
    apply Classical.byContradiction; intro h
    have : u=0 := by omega
    subst this; simp at e; omega
  have u2 : 2≤u := by
    apply Classical.byContradiction; intro h
    have : u=1 := by omega
    subst this; apply na; rw [e]; simpa using hr
  have w : S.Uses (S.F+c-p) r := by
    unfold Uses; rw [e]
    have := S.natMul119 hr.1 (u-1)
    apply S.via this
    have : ((u-1:Nat):Int)=(u:Int)-1 := by omega
    rw [this,Int.sub_mul,Int.one_mul]
  refine ⟨u,e,u2,?_,?_,?_⟩
  · apply S.via (hp.1.1.2 _ hr.1 rp)
    rw [Int.sub_mul,Int.one_mul]; omega
  · rw [← e, show S.F+c-(S.F+c-p)=p by omega]; exact hp.1.1.1
  · apply Nat.lt_of_not_le
    intro l
    obtain ⟨n0,w',hw,nz⟩ := cr.1
    cases w' with
    | nil =>
      have := hw.2; rw [multValue] at this; simp at this
      have : (0:Int)<(n:Int)*r := Int.mul_pos (by omega) rp
      omega
    | cons z rest =>
      have hz : S.Atom z := hw.1 z (by simp)
      have zr : z≠r := fun h => nz (h ▸ by simp)
      have uz : S.Uses (mult r n) z := (S.fullSupport hz).mpr ⟨_,hw,by simp⟩
      rw [multValue] at uz
      apply zr
      apply sg z hz
      unfold Uses at uz ⊢
      have := S.add uz (S.natMul119 hr.1 (u-n))
      apply S.via this
      have : ((u-n:Nat):Int)=(u:Int)-(n:Int) := by omega
      rw [this,e,Int.sub_mul]; omega

/-- Type at least five gives three distinct external labels. -/
theorem threeExternal119 (big : ¬ S.Bound 4) :
    ∃ p q r, S.ExternalNG g p ∧ S.ExternalNG g q ∧ S.ExternalNG g r ∧
      p≠q ∧ p≠r ∧ q≠r := by
  apply Classical.byContradiction
  intro no
  apply big
  have cover : ∃ M : List Int, M.length ≤ 2 ∧ ∀ z, S.ExternalNG g z → z ∈ M := by
    by_cases e1 : ∃ p, S.ExternalNG g p
    · obtain ⟨p,hp⟩ := e1
      by_cases e2 : ∃ q, S.ExternalNG g q ∧ q≠p
      · obtain ⟨q,hq,qp⟩ := e2
        refine ⟨[p,q],by simp,fun z hz => ?_⟩
        apply Classical.byContradiction
        intro m
        simp at m
        exact no ⟨p,q,z,hp,hq,hz,Ne.symm qp,fun e => m.1 e.symm,fun e => m.2 e.symm⟩
      · refine ⟨[p],by simp,fun z hz => ?_⟩
        apply Classical.byContradiction
        intro m
        simp at m
        exact e2 ⟨z,hz,m⟩
    · exact ⟨[],by simp,fun z hz => (e1 ⟨z,hz⟩).elim⟩
  obtain ⟨M,len,inc⟩ := cover
  intro l nd all
  have := subLength l (S.F::g::M) nd (by
    intro z hz
    by_cases a : z=S.F
    · simp [a]
    by_cases b : z=g
    · simp [b]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (inc z ⟨⟨all z hz,a⟩,b⟩)))
  simp at this
  omega

/-- The exchange setting: everything `ExchangeCase` provides, together with a
hypothetical type at least five, three distinct externals and the full atom frame. -/
structure Ex119 (c k g a b d : Int) : Prop where
  five : S.Five
  ng : S.NG
  packet : S.PacketNG c k g
  frame : S.Frame c k a b d
  none : ∀ η, S.PF η → ¬ S.UniformNG c k η
  big : ¬ S.Bound 4
  outs : ∃ p q r, S.ExternalNG g p ∧ S.ExternalNG g q ∧ S.ExternalNG g r ∧
    p≠q ∧ p≠r ∧ q≠r
  exch : ∃ x y r, S.Atom x ∧ S.Atom y ∧ S.Atom r ∧ x≠y ∧ x≠c ∧ x≠k ∧ y≠c ∧ y≠k ∧
    r≠x ∧ r≠y ∧ S.Uses (x+y) r

def Exchange119 := ∀ T : NS, ∀ c k g a b d, T.Ex119 c k g a b d → False

/-- `ExchangeCase` follows from the contradiction in the exchange setting. -/
theorem exchange119 (h : Exchange119) : ExchangeCase := by
  intro T five ng c k g t none x y r hx hy hr xy xc xk yc yk rx ry u
  apply Classical.byContradiction
  intro big
  obtain ⟨a,b,d,f⟩ := T.frameExists five t.left t.right (Int.ne_of_lt t.lt)
  exact h T c k g a b d ⟨five,ng,t,f,none,big,T.threeExternal119 big,
    ⟨x,y,r,hx,hy,hr,xy,xc,xk,yc,yk,rx,ry,u⟩⟩

/-- In the exchange setting no three distinct atoms share a full level. -/
theorem noThree119 (e : S.Ex119 c k g a b d) {x y z u v K : Int}
    (hu : S.Atom u) (hv : S.Atom v)
    (cover : ∀ w, S.Atom w → w=x ∨ w=y ∨ w=z ∨ w=u ∨ w=v)
    (row : S.Admissible K) (px : S.PF (K-x)) (py : S.PF (K-y)) (pz : S.PF (K-z))
    (hx : S.Atom x) : False :=
  e.big (S.threeBound ⟨row,px,py,pz,
    S.via (px.2 _ hx.1 hx.2.1) (by omega),cover⟩ hu hv)
end P20.NS
