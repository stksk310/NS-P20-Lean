module

public import P20.Reduction.Collision

@[expose] public section

namespace P20.NS
variable (S : NS) {K a b c k g p r : Int}

theorem collisionFour (five : S.Five) (rows : S.Admissible K)
    (ha : S.Atom a) (hb : S.Atom b) (hc : S.Atom c)
    (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (pa : S.PF (K-a)) (pb : S.PF (K-b)) (pc : S.PF (K-c)) : S.Bound 4 := by
  have m := pa.2 _ ha.1 ha.2.1
  rw [show K-a+a=K by omega] at m
  obtain ⟨i,j,l,t⟩ := S.frameExists five ha hb ab
  rcases t.gen c hc with e|e|e|e|e
  · exact S.threeBound ⟨rows,pa,pb,pc,m,fun z h => by have := t.gen z h; grind⟩ t.hj t.hk
  · exact (ac e.symm).elim
  · exact (bc e.symm).elim
  · exact S.threeBound ⟨rows,pa,pb,pc,m,fun z h => by have := t.gen z h; grind⟩ t.hi t.hk
  · exact S.threeBound ⟨rows,pa,pb,pc,m,fun z h => by have := t.gen z h; grind⟩ t.hi t.hj

def ExternalNG (g p : Int) := S.P p ∧ p≠g

structure PacketNG (c k g : Int) : Prop extends PairNG S c k g where
  exactRows : ∀ z, S.Atom z → S.PF (S.F+c-z) → z=c ∨ z=k
  packet : ∀ p, S.ExternalNG g p → S.mem (S.F+c-p) ∧ 0<S.F+c-p ∧
    ¬ S.Atom (S.F+c-p)
  deletion : ∀ p, S.ExternalNG g p → ∀ r, S.Atom r → S.Uses (S.F+c-p) r →
    r≠c ∧ r≠k ∧ S.mem (p+r) ∧ ¬ S.Uses (p+r) c ∧ ¬ S.Uses (p+r) k ∧ ¬ S.Uses (p+r) r

theorem packetExists (five : S.Five) (ng : S.NG) (na : ¬ S.AS) (big : ¬ S.Bound 4) :
    ∃ c k g, S.PacketNG c k g := by
  obtain ⟨c,k,g,t⟩ := S.firstPair ng na
  have e := t.eq
  have lt := t.lt
  have x : S.PF (S.F+c-c) := by rw [show S.F+c-c=S.F by omega]; exact S.lastPF
  have y : S.PF (S.F+c-k) := by rw [show S.F+c-k=g by omega]; exact t.label.1
  have two : ∀ z, S.Atom z → S.PF (S.F+c-z) → z=c ∨ z=k := by
    intro z hz h
    by_cases d : z=c
    · exact .inl d
    by_cases f : z=k
    · exact .inr f
    exact (big (S.collisionFour five t.rows t.left t.right hz (by omega)
      (Ne.symm d) (Ne.symm f) x y h)).elim
  refine ⟨c,k,g,t,two,?_,?_⟩
  · rintro p ⟨⟨hp,d⟩,f⟩
    have := S.upper hp
    have := t.left.2.1
    refine ⟨t.rows p hp,by omega,fun h => ?_⟩
    have z := two _ h (by rw [show S.F+c-(S.F+c-p)=p by omega]; exact hp)
    omega
  · rintro p ⟨⟨hp,d⟩,f⟩ r hr w
    have dc := S.deleteRow hp x (by omega)
    have dk := S.deleteRow hp y (by omega)
    refine ⟨fun l => dc (l ▸ w),fun l => dk (l ▸ w),hp.2 _ hr.1 hr.2.1,
      S.deleteReturn x w,S.deleteReturn y w,?_⟩
    unfold Uses
    rw [show p+r-r=p by omega]; exact hp.1

def PacketBound := ∀ S : NS, S.Five → S.NG → ∀ c k g, S.PacketNG c k g → S.Bound 4

theorem packetEquiv : P20.NonASBranch ↔ PacketBound := by
  constructor
  · intro n T five ng c k g t
    exact n T five ng (fun h => t.fail (T.allLast.mp h _ t.right))
  · intro h T five ng na
    apply Classical.byContradiction
    intro big
    obtain ⟨c,k,g,t⟩ := T.packetExists five ng na big
    exact big (h T five ng c k g t)

theorem combinedNG (a : Frontier) (n : PacketBound) : P20.Goal :=
  frontierP20 a (packetEquiv.mpr n)
end P20.NS
