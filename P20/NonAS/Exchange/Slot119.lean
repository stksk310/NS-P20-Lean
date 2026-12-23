module

public import P20.NonAS.Exchange.Center119
public import P20.NonAS.Exchange.Herzog119

@[expose] public section

namespace P20.NS
open P20.Herzog
variable (S : NS) {c k g a b d p q r : Int}

/-! Slots of packets (E10 §4.1).  With nonsymmetric Herzog data for the residual
atoms, an external whose packet uses two residual atoms lies on one of the two
lines `h_e-λ·z` (z the third atom) below the endpoints of `⟨a,b,d⟩`; one line
carries at most one external, so at most two externals use any residual pair. -/

theorem intMul119 (hr : S.mem r) {i : Int} (hi : 0≤i) : S.mem (i*r) := by
  have := S.natMul119 hr i.toNat
  rwa [show (i.toNat:Int)=i by omega] at this

theorem memOfMem3 (ha : S.mem a) (hb : S.mem b) (hd : S.mem d) {v : Int}
    (h : Mem3 a b d v) : S.mem v := by
  obtain ⟨i,j,k,hi,hj,hk,e⟩ := h
  rw [e]
  exact S.add (S.add (S.intMul119 ha hi) (S.intMul119 hb hj)) (S.intMul119 hd hk)

/-- Two PF numbers on one line `h-λ·z` coincide. -/
theorem lineOne119 (hz : S.mem r) {h l l' : Int}
    (hp : S.PF (h-l*r)) (hq : S.PF (h-l'*r)) : l*r=l'*r := by
  apply Classical.byContradiction
  intro ne
  rcases Int.le_total l l' with x|x
  · apply S.excludes hq hp (by omega)
    have := S.intMul119 hz (show 0≤l'-l by omega)
    rw [Int.sub_mul] at this
    exact S.via this (by omega)
  · apply S.excludes hp hq (by omega)
    have := S.intMul119 hz (show 0≤l-l' by omega)
    rw [Int.sub_mul] at this
    exact S.via this (by omega)

/-- In the exchange setting an external whose packet uses `a` and `b` lies in an
`ab` slot: `p=h1-λd` (`0≤λ<δ2`) or `p=h2-λd` (`0≤λ<δ1`). -/
theorem slotExternal119 (e : S.Ex119 c k g a b d) {ra rb rd x1 y1 x2 y2 x3 y3 : Int}
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (e1 : ra*a=x1*b+y1*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b)
    (hp : S.ExternalNG g p) (ua : S.Uses (S.F+c-p) a) (ub : S.Uses (S.F+c-p) b) :
    (∃ l, 0≤l ∧ l<y2 ∧ p=-a+(x1-1)*b+(rd-1)*d-l*d) ∨
    (∃ l, 0≤l ∧ l<y1 ∧ p=-a+(rb-1)*b+(y1-1)*d-l*d) := by
  have f := e.frame
  have nd := f.nd
  simp at nd
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  have covA : ∀ z, S.Atom z → z=b ∨ z=a ∨ z=d ∨ z=c ∨ z=k := by
    intro z hz; have := f.gen z hz; omega
  have covB : ∀ z, S.Atom z → z=a ∨ z=b ∨ z=d ∨ z=c ∨ z=k := by
    intro z hz; have := f.gen z hz; omega
  obtain ⟨x,y,ex⟩ := S.centerLeaf119 e.packet hp covA ha ua
  obtain ⟨x',y',ex'⟩ := S.centerLeaf119 e.packet hp covB hb ub
  apply slotAB ha.2.1 hb.2.1 hd.2.1 ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
  · intro m
    exact hp.1.1.1 (S.memOfMem3 ha.1 hb.1 hd.1 m)
  · exact ⟨0,x,y,by omega,by omega,by omega,by rw [Int.zero_mul]; omega⟩
  · exact ⟨x',0,y',by omega,by omega,by omega,by rw [Int.zero_mul]; omega⟩

/-- Capacity of a face: no three distinct externals have packets using both `a` and `b`. -/
theorem faceTwo119 (e : S.Ex119 c k g a b d) {ra rb rd x1 y1 x2 y2 x3 y3 : Int}
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (e1 : ra*a=x1*b+y1*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b)
    {p₁ p₂ p₃ : Int} (h₁ : S.ExternalNG g p₁) (h₂ : S.ExternalNG g p₂) (h₃ : S.ExternalNG g p₃)
    (n₁ : p₁≠p₂) (n₂ : p₁≠p₃) (n₃ : p₂≠p₃)
    (a₁ : S.Uses (S.F+c-p₁) a) (b₁ : S.Uses (S.F+c-p₁) b)
    (a₂ : S.Uses (S.F+c-p₂) a) (b₂ : S.Uses (S.F+c-p₂) b)
    (a₃ : S.Uses (S.F+c-p₃) a) (b₃ : S.Uses (S.F+c-p₃) b) : False := by
  have hd := e.frame.hk
  have sl := fun {p : Int} (hp : S.ExternalNG g p) ua ub =>
    S.slotExternal119 (p:=p) e ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 hp ua ub
  have one : ∀ {h p p' l l' : Int}, S.ExternalNG g p → S.ExternalNG g p' →
      p=h-l*d → p'=h-l'*d → p=p' := by
    intro h p p' l l' hp hp' u u'
    subst u u'
    have := S.lineOne119 hd.1 hp.1.1 hp'.1.1
    omega
  rcases sl h₁ a₁ b₁ with ⟨l1,_,_,u1⟩|⟨l1,_,_,u1⟩ <;>
  rcases sl h₂ a₂ b₂ with ⟨l2,_,_,u2⟩|⟨l2,_,_,u2⟩ <;>
  rcases sl h₃ a₃ b₃ with ⟨l3,_,_,u3⟩|⟨l3,_,_,u3⟩
  all_goals first
    | exact n₁ (one h₁ h₂ u1 u2)
    | exact n₂ (one h₁ h₃ u1 u3)
    | exact n₃ (one h₂ h₃ u2 u3)

/-- The exchange setting does not depend on the order of the residual atoms. -/
theorem exSwap119 (e : S.Ex119 c k g a b d) : S.Ex119 c k g a d b := by
  have f := e.frame
  have nd := f.nd
  simp at nd
  exact ⟨e.five,e.ng,e.packet,⟨f.ha,f.hx,f.hi,f.hk,f.hj,fun z hz => by have := f.gen z hz; omega,
    by simp; omega⟩,e.none,e.big,e.outs,e.exch⟩

theorem exRot119 (e : S.Ex119 c k g a b d) : S.Ex119 c k g b d a := by
  have f := e.frame
  have nd := f.nd
  simp at nd
  exact ⟨e.five,e.ng,e.packet,⟨f.ha,f.hx,f.hj,f.hk,f.hi,fun z hz => by have := f.gen z hz; omega,
    by simp; omega⟩,e.none,e.big,e.outs,e.exch⟩

/-- In a uniquely factored element using two atoms, removing one keeps the other. -/
theorem uniqueKeep119 {v x y : Int} (un : S.UniqueF v) (hx : S.Atom x) (hy : S.Atom y)
    (xy : x≠y) (ux : S.Uses v x) (uy : S.Uses v y) : S.Uses (v-y) x := by
  obtain ⟨w,hw,hm⟩ := (S.fullSupport hx).mp ux
  obtain ⟨w',hw'⟩ := S.factor uy
  have z : S.Z v (y::w') := ⟨fun t ht => by
      rcases List.mem_cons.mp ht with h|h
      · exact h ▸ hy
      · exact hw'.1 t h, by rw [List.sum_cons,hw'.2]; omega⟩
  have pm := un _ _ hw z
  have m := pm.mem_iff.mp hm
  rcases List.mem_cons.mp m with h|h
  · exact (xy h).elim
  · exact (S.fullSupport hx).mpr ⟨w',hw',h⟩

/-- A pure packet `u·a` has `u` below the residual critical index of `a`. -/
theorem singleBelow119 {s ra x1 y1 : Int} (hs : S.mem s) {a b d : Int}
    (ha : S.Atom a) (hb : S.Atom b) (hd : S.Atom d) (ab : a≠b)
    (sg : S.Single s a) (p1 : 0<x1) (q1 : 0<y1) (e1 : ra*a=x1*b+y1*d) :
    ∃ u : Int, 0≤u ∧ u<ra ∧ s=u*a := by
  obtain ⟨n,e⟩ := S.onlyMult hs sg
  rw [multValue] at e
  refine ⟨n,by omega,?_,e⟩
  apply Classical.byContradiction
  intro z
  refine ab (Eq.symm (sg b hb ?_))
  unfold Uses
  have := S.add (S.add (S.intMul119 ha.1 (show 0≤(n:Int)-ra by omega))
    (S.intMul119 hb.1 (show 0≤x1-1 by omega))) (S.intMul119 hd.1 (show 0≤y1 by omega))
  apply S.via this
  rw [e,Int.sub_mul,Int.sub_mul,Int.one_mul]; omega

/-- Singleton cancellation (E10 §4.1): a pure packet on `a` excludes every
label `p` in the slot `(ab,h1)` (`λ<δ2`) whose packet minus `b` still uses `a`:
the packet level would contain `C_a` copies of `a`, beyond the singleton cap. -/
theorem cancelSingleton119 (e : S.Ex119 c k g a b d) {ra rb rd x1 y1 x2 y2 x3 y3 : Int}
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (e1 : ra*a=x1*b+y1*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b)
    {s : Int} (hs : S.ExternalNG g s) (sg : S.Single (S.F+c-s) a)
    {l : Int} (l1 : l<y2) (slot : p=-a+(x1-1)*b+(rd-1)*d-l*d)
    (uab : S.Uses (S.F+c-p-b) a) : False := by
  have f := e.frame
  have nd := f.nd
  simp at nd
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  obtain ⟨⟨f2,_⟩,_⟩ := endpoints ha.2.1 hb.2.1 hd.2.1 ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
  obtain ⟨m,_,_⟩ := e.packet.packet s hs
  obtain ⟨u,u0,u1,eu⟩ := S.singleBelow119 m ha hb hd (by omega) sg p1 q1 e1
  -- K - ra·a is in S
  have pb : p+b=(ra-1)*a+(y2-1-l)*d := by
    rw [slot]; rw [Int.sub_mul (y2-1) l d]; omega
  have kr : S.mem (S.F+c-ra*a) := by
    have h1 : S.mem (S.F+c-p-b-a) := uab
    have h2 := S.intMul119 hd.1 (show 0≤y2-1-l by omega)
    have := S.add h1 h2
    apply S.via this
    have : (ra-1)*a=ra*a-a := by rw [Int.sub_mul,Int.one_mul]
    omega
  have := S.add kr (S.intMul119 ha.1 (show 0≤ra-u by omega))
  apply hs.1.1.1
  apply S.via this
  rw [Int.sub_mul]; omega

/-- A uniquely factored packet using two atoms makes their sum rigid. -/
theorem packetRigid119 {v x y : Int} (un : S.UniqueF v) (hx : S.Atom x) (hy : S.Atom y)
    (xy : x≠y) (ux : S.Uses v x) (uy : S.Uses v y) : S.RigidNG x y := by
  have k := S.uniqueKeep119 un hx hy xy ux uy
  exact S.uniqueDvdRigid119 un hx hy (by unfold Uses at k; exact S.via k (by omega))

/-- Two pure packets on one atom belong to the same external. -/
theorem singletonOne119 (t : S.PacketNG c k g) {p q : Int} (hp : S.ExternalNG g p)
    (hq : S.ExternalNG g q) (hr : S.Atom r)
    (sp : S.Single (S.F+c-p) r) (sq : S.Single (S.F+c-q) r) : p=q := by
  obtain ⟨mp,_,_⟩ := t.packet p hp
  obtain ⟨mq,_,_⟩ := t.packet q hq
  obtain ⟨n,en⟩ := S.onlyMult mp sp
  obtain ⟨n',en'⟩ := S.onlyMult mq sq
  rw [multValue] at en en'
  have := S.lineOne119 (h:=S.F+c) (l:=n) (l':=n') hr.1
    (by rw [show S.F+c-(n:Int)*r=p by omega]; exact hp.1.1)
    (by rw [show S.F+c-(n':Int)*r=q by omega]; exact hq.1.1)
  omega

/-- Exchange form of the pair test: if each residual pair is used together by
a uniquely factored packet, the exchange setting is contradictory. -/
theorem packetsClose119 (e : S.Ex119 c k g a b d) {u v w : Int}
    (uu : S.UniqueF u) (uv : S.UniqueF v) (uw : S.UniqueF w)
    (ua : S.Uses u a) (ub : S.Uses u b) (va : S.Uses v a) (vd : S.Uses v d)
    (wb : S.Uses w b) (wd : S.Uses w d) : False := by
  have f := e.frame
  have nd := f.nd
  simp at nd
  exact S.exchangeRigid119 e
    (S.packetRigid119 uu f.hi f.hj (by omega) ua ub)
    (S.packetRigid119 uv f.hi f.hk (by omega) va vd)
    (S.packetRigid119 uw f.hj f.hk (by omega) wb wd)
end P20.NS
