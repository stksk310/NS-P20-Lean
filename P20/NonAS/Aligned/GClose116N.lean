module

public import P20.NonAS.Aligned.GEnv116N

@[expose] public section

namespace P20.NS
open P20.Knap116N
variable {S : NS} {c k g η θ n m : Int}

/-- the three residual atoms of a five-generated semigroup. -/
theorem residual3 (five : S.Five) (hc : S.Atom c) (hk : S.Atom k) (ne : c ≠ k) :
    ∃ a1 a2 a3, S.Atom a1 ∧ S.Atom a2 ∧ S.Atom a3 ∧
      a1 ≠ c ∧ a1 ≠ k ∧ a2 ≠ c ∧ a2 ≠ k ∧ a3 ≠ c ∧ a3 ≠ k ∧ a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 ∧
      ∀ z, S.Atom z → z=c ∨ z=k ∨ z=a1 ∨ z=a2 ∨ z=a3 := by
  obtain ⟨l, nd, len, iff⟩ := five
  have mc : c ∈ l := (iff c).mpr hc
  have mk : k ∈ l.erase c := (List.mem_erase_of_ne (Ne.symm ne)).mpr ((iff k).mpr hk)
  have nd1 := nd.erase c
  have nd2 := nd1.erase k
  have len2 : ((l.erase c).erase k).length = 3 := by
    rw [List.length_erase_of_mem mk, List.length_erase_of_mem mc, len]
  have memIff : ∀ z, z ∈ (l.erase c).erase k ↔ z ≠ k ∧ z ≠ c ∧ S.Atom z := by
    intro z
    rw [nd1.mem_erase_iff, nd.mem_erase_iff, iff]
  match h : (l.erase c).erase k, len2, nd2 with
  | [a1, a2, a3], _, nd3 =>
    have m1 := (memIff a1).mp (by rw [h]; simp)
    have m2 := (memIff a2).mp (by rw [h]; simp)
    have m3 := (memIff a3).mp (by rw [h]; simp)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_or, and_true] at nd3
    refine ⟨a1, a2, a3, m1.2.2, m2.2.2, m3.2.2, m1.2.1, m1.1, m2.2.1, m2.1, m3.2.1, m3.1,
      nd3.1.1, nd3.1.2, nd3.2.1, fun z hz => ?_⟩
    by_cases e1 : z = c
    · exact .inl e1
    by_cases e2 : z = k
    · exact .inr (.inl e2)
    have := (memIff z).mpr ⟨e2, e1, hz⟩
    rw [h] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    exact .inr (.inr this)

namespace GSet
variable {L : Nat} (G : S.GSet c k g L)
include G

/-- the depth-one element is a residual atom, and the other two have larger distinct depths. -/
theorem labels {x y z : Int} (hx : S.Atom x) (hy : S.Atom y) (hz : S.Atom z)
    (xc : x ≠ c) (xk : x ≠ k) (yc : y ≠ c) (yk : y ≠ k) (zc : z ≠ c) (zk : z ≠ k)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (cover : ∀ w, S.Atom w → w=c ∨ w=k ∨ w=x ∨ w=y ∨ w=z) :
    S.EnvelopeNG g g := by
  have kp := G.kpos
  obtain ⟨dx, bx, ex⟩ := G.depOf (G.atomPure hx xc xk)
  obtain ⟨dy, by', ey⟩ := G.depOf (G.atomPure hy yc yk)
  obtain ⟨dz, bz, ez⟩ := G.depOf (G.atomPure hz zc zk)
  have p0 := G.pt0
  have px : 0 < dx := Nat.pos_of_ne_zero fun h => by rw [h, p0] at ex; have := hx.2.1; omega
  have py : 0 < dy := Nat.pos_of_ne_zero fun h => by rw [h, p0] at ey; have := hy.2.1; omega
  have pz : 0 < dz := Nat.pos_of_ne_zero fun h => by rw [h, p0] at ez; have := hz.2.1; omega
  have b1 : (1:Int) ≤ k - L - 1 := by omega
  have hp1 := (G.ptSpec (t := 1) (by simpa using b1)).1
  obtain ⟨i, j, l, e⟩ := S.pureRepr cover hp1.1.1 hp1.2 (GSet.pureNoK hp1)
  obtain ⟨bb, ee⟩ := G.monoDep hx.1 hy.1 hz.1 bx by' bz px py pz ex ey ez i j l (by rw [← e]; exact hp1)
  have one := G.ptInj (a := 1) (by simpa using b1) bb (by rw [← ee, ← e])
  have li := Nat.le_mul_of_pos_right i px
  have lj := Nat.le_mul_of_pos_right j py
  have ll := Nat.le_mul_of_pos_right l pz
  -- distinct depths
  have dxy : dx ≠ dy := fun h => xy (by rw [ex, ey, h])
  have dxz : dx ≠ dz := fun h => xz (by rw [ex, ez, h])
  have dyz : dy ≠ dz := fun h => yz (by rw [ey, ez, h])
  have perm : ∀ a1 a2 a3 : Int, (∀ w, w=x ∨ w=y ∨ w=z → w=a1 ∨ w=a2 ∨ w=a3) →
      ∀ w, S.Atom w → w=c ∨ w=k ∨ w=a1 ∨ w=a2 ∨ w=a3 := by
    intro a1 a2 a3 hperm w hw
    rcases cover w hw with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (hperm w h))
  have depthOne : (dx = 1) ∨ (dy = 1) ∨ (dz = 1) := by
    have : (i = 1 ∧ j = 0 ∧ l = 0) ∨ (i = 0 ∧ j = 1 ∧ l = 0) ∨ (i = 0 ∧ j = 0 ∧ l = 1) ∨
        (i = 0 ∧ j = 0 ∧ l = 0) := by omega
    rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp at one <;> omega
  rcases depthOne with h1 | h1 | h1
  · rcases Nat.lt_or_ge dy dz with h | h
    · exact G.envelope (perm x y z (fun w h => h)) hx hy hz (by rw [ex, h1]) ey ez (by omega) h bz
    · exact G.envelope (perm x z y (fun w h => by rcases h with h|h|h <;> simp [h])) hx hz hy
        (by rw [ex, h1]) ez ey (by omega) (by omega) by'
  · rcases Nat.lt_or_ge dx dz with h | h
    · exact G.envelope (perm y x z (fun w h => by rcases h with h|h|h <;> simp [h])) hy hx hz
        (by rw [ey, h1]) ex ez (by omega) h bz
    · exact G.envelope (perm y z x (fun w h => by rcases h with h|h|h <;> simp [h])) hy hz hx
        (by rw [ey, h1]) ez ex (by omega) (by omega) bx
  · rcases Nat.lt_or_ge dx dy with h | h
    · exact G.envelope (perm z x y (fun w h => by rcases h with h|h|h <;> simp [h])) hz hx hy
        (by rw [ez, h1]) ex ey (by omega) h by'
    · exact G.envelope (perm z y x (fun w h => by rcases h with h|h|h <;> simp [h])) hz hy hx
        (by rw [ez, h1]) ey ex (by omega) (by omega) bx

end GSet

/-- **η = g closes**: in the aligned case with common label `g`, externals form one orbit. -/
theorem gOrbit116N (five : S.Five) (t : S.AlignedNG c k g η θ n m) (h : η = g) :
    ∀ p q, S.ExternalNG g p → S.ExternalNG g q → q=p ∨ q=η-p := by
  obtain ⟨L, G⟩ := S.gSet t h
  obtain ⟨x, y, z, hx, hy, hz, xc, xk, yc, yk, zc, zk, xy, xz, yz, cover⟩ :=
    residual3 five G.hc G.hk (by have := G.lt; omega)
  have env : S.EnvelopeNG g η := by rw [h]; exact G.labels hx hy hz xc xk yc yk zc zk xy xz yz cover
  exact S.envelopeOrbit t env

theorem gBound116N (five : S.Five) (t : S.AlignedNG c k g η θ n m) (h : η = g) : S.Bound 4 :=
  S.orbitBound (gOrbit116N five t h)
end P20.NS

namespace P20.NS
/-- The remaining obligation of the aligned case: the η=F branch provides the envelope. -/
def FEnvelope116N : Prop := ∀ T : NS, T.Five → ∀ c k g η θ n m : Int,
  T.AlignedNG c k g η θ n m → η = T.F → T.EnvelopeNG g η

theorem alignedOrbitOfF (f : FEnvelope116N) : AlignedOrbit116N := by
  intro T five _ c k g η θ n m t _ p q hp hq
  rcases t.order with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩
  · exact T.envelopeOrbit t (f T five c k g η θ n m t h) p q hp hq
  · exact gOrbit116N five t h p q hp hq

theorem alignedVisibleOfF (f : FEnvelope116N) : AlignedVisible107 :=
  alignedOrbitEquiv116N.mp (alignedOrbitOfF f)
end P20.NS
