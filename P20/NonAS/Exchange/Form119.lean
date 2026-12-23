module

public import P20.NonAS.Exchange.Unique119

@[expose] public section

namespace P20.NS
variable (S : NS) {c k g a b d x y z r : Int}

/-! Pair sums without Herzog moves.  For three atoms `x,y,z` completing the two
cores to the five atoms, a sum `x+y` that avoids both cores is rigid unless it
is a multiple of the third atom `z`.  Thus every uniqueness statement for a
residual pair sum in E10 reduces to excluding a single relation `x+y=n·z`. -/

/-- The only possible non-rigidity of a core-free pair sum is `x+y=n·z`. -/
theorem nonRigidForm119 (hx : S.Atom x) (hy : S.Atom y) (hz : S.Atom z)
    (cover : ∀ w, S.Atom w → w=x ∨ w=y ∨ w=z ∨ w=c ∨ w=k)
    (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (hr : S.Atom r) (rx : r≠x) (ry : r≠y) (u : S.Uses (x+y) r) :
    S.Uses (x+y) c ∨ S.Uses (x+y) k ∨ ∃ n : Nat, x+y=(n:Int)*z := by
  by_cases uc : S.Uses (x+y) c
  · exact .inl uc
  by_cases uk : S.Uses (x+y) k
  · exact .inr (.inl uk)
  right; right
  -- the third atom is the one used
  have rz : r=z := by
    rcases cover r hr with e|e|e|e|e
    · exact (rx e).elim
    · exact (ry e).elim
    · exact e
    · exact (uc (e ▸ u)).elim
    · exact (uk (e ▸ u)).elim
  subst rz
  have m : S.mem (x+y-r) := u
  have up : ∀ w, S.Uses (x+y-r) w → S.Uses (x+y) w := fun w h =>
    S.usesMore h (by rw [show x+y-(x+y-r)=r by omega]; exact hr.1)
  have single : S.Single (x+y-r) r := by
    intro w hw h
    rcases cover w hw with e|e|e|e|e
    · -- uses x: then y-r ∈ S splits the atom y
      subst e
      have m2 : S.mem (y-r) := S.via h (by omega)
      have := hy.2.2 r (y-r) hr.1 m2 (by omega)
      have := hr.2.1; omega
    · subst e
      have m2 : S.mem (x-r) := S.via h (by omega)
      have := hx.2.2 r (x-r) hr.1 m2 (by omega)
      have := hr.2.1; omega
    · exact e
    · exact (uc (e ▸ up w h)).elim
    · exact (uk (e ▸ up w h)).elim
  obtain ⟨n,e⟩ := S.onlyMult m single
  rw [multValue] at e
  exact ⟨n+1,by push_cast; rw [Int.add_mul,Int.one_mul]; omega⟩

/-- Conversely: a core-free pair sum that is not a multiple of the third atom is rigid. -/
theorem pairRigid119 (hx : S.Atom x) (hy : S.Atom y) (hz : S.Atom z)
    (cover : ∀ w, S.Atom w → w=x ∨ w=y ∨ w=z ∨ w=c ∨ w=k)
    (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (nc : ¬ S.Uses (x+y) c) (nk : ¬ S.Uses (x+y) k)
    (nm : ∀ n : Nat, x+y≠(n:Int)*z) : S.RigidNG x y := by
  apply Classical.byContradiction
  intro h
  obtain ⟨r,hr,rx,ry,u⟩ := S.nonrigidWord hx hy h
  rcases S.nonRigidForm119 hx hy hz cover xy xz yz hr rx ry u with e|e|⟨n,e⟩
  · exact nc e
  · exact nk e
  · exact nm n e

/-- A pair sum dividing the packet level is core-free (CORE). -/
theorem levelFree119 (t : S.PacketNG c k g) (dv : S.mem (S.F+c-(x+y))) :
    ¬ S.Uses (x+y) c ∧ ¬ S.Uses (x+y) k := by
  exact S.core119 t dv

/-- Sharp form of the exchange hypothesis: some ordering `x,y,z` of the residual
atoms has `x+y` using a core atom or `x+y=n·z`. -/
theorem exchangeForm119 (e : S.Ex119 c k g a b d) :
    ∃ x y z, ((x=a ∧ y=b ∧ z=d) ∨ (x=a ∧ y=d ∧ z=b) ∨ (x=b ∧ y=d ∧ z=a)) ∧
      (S.Uses (x+y) c ∨ S.Uses (x+y) k ∨ ∃ n : Nat, x+y=(n:Int)*z) := by
  have f := e.frame
  have nd := f.nd
  simp at nd
  have cov : ∀ x y z, ((x=a ∧ y=b ∧ z=d) ∨ (x=a ∧ y=d ∧ z=b) ∨ (x=b ∧ y=d ∧ z=a)) →
      ∀ w, S.Atom w → w=x ∨ w=y ∨ w=z ∨ w=c ∨ w=k := by
    intro x y z h w hw
    have := f.gen w hw
    rcases h with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩ <;> subst h1 h2 h3 <;> omega
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  have go : ∀ x y z, ((x=a ∧ y=b ∧ z=d) ∨ (x=a ∧ y=d ∧ z=b) ∨ (x=b ∧ y=d ∧ z=a)) →
      ¬ S.RigidNG x y →
      ∃ x y z, ((x=a ∧ y=b ∧ z=d) ∨ (x=a ∧ y=d ∧ z=b) ∨ (x=b ∧ y=d ∧ z=a)) ∧
      (S.Uses (x+y) c ∨ S.Uses (x+y) k ∨ ∃ n : Nat, x+y=(n:Int)*z) := by
    intro x y z h nr
    have atoms : S.Atom x ∧ S.Atom y ∧ S.Atom z := by
      rcases h with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩ <;> subst h1 h2 h3 <;>
        exact ⟨by assumption,by assumption,by assumption⟩
    have ne : x≠y ∧ x≠z ∧ y≠z := by
      rcases h with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩ <;> subst h1 h2 h3 <;> omega
    obtain ⟨r,hr,rx,ry,u⟩ := S.nonrigidWord atoms.1 atoms.2.1 nr
    exact ⟨x,y,z,h,S.nonRigidForm119 atoms.1 atoms.2.1 atoms.2.2 (cov x y z h)
      ne.1 ne.2.1 ne.2.2 hr rx ry u⟩
  by_cases ab : S.RigidNG a b
  · by_cases ad : S.RigidNG a d
    · by_cases bd : S.RigidNG b d
      · exact (S.exchangeRigid119 e ab ad bd).elim
      · exact go b d a (.inr (.inr ⟨rfl,rfl,rfl⟩)) bd
    · exact go a d b (.inr (.inl ⟨rfl,rfl,rfl⟩)) ad
  · exact go a b d (.inl ⟨rfl,rfl,rfl⟩) ab
end P20.NS
