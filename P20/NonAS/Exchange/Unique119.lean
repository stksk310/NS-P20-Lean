module

public import P20.NonAS.Exchange.Setting119

@[expose] public section

namespace P20.NS
variable (S : NS) {c k g a b d v x y : Int}

/-! Unique factorizations and the exchange shortcut.  E10 closes many
branches by showing that all three residual pair sums are unique in `S`
and then refuting the resulting uniform source by reflection.  In the
exchange setting a non-unique residual pair sum is given, so every such
branch closes as soon as the three sums are known to be unique. -/

/-- `v` has a single factorization up to order. -/
def UniqueF (v : Int) := ∀ w w', S.Z v w → S.Z v w' → w.Perm w'

theorem rigidSymm119 (h : S.RigidNG x y) : S.RigidNG y x := by
  intro u w hu hw pu pw e
  exact (h u w hu hw pu pw (by omega)).symm

/-- A sum that uses a third atom is not rigid. -/
theorem usesNotRigid119 (hx : S.Atom x) (hy : S.Atom y) {r : Int} (hr : S.Atom r)
    (rx : r≠x) (ry : r≠y) (u : S.Uses (x+y) r) : ¬ S.RigidNG x y := by
  intro h
  have := S.pos u
  have pos : 0<x+y-r := by
    apply Classical.byContradiction; intro n
    have e : r=x+y := by omega
    have := hr.2.2 x y hx.1 hy.1 e
    have := hx.2.1; have := hy.2.1; omega
  rcases h r (x+y-r) hr.1 u hr.2.1 pos (by omega) with e|e
  · exact rx e
  · exact ry e

/-- Positive elements have nonempty factorizations. -/
theorem factorPos (hv : S.mem v) (p : 0<v) : ∃ z w, S.Z v (z::w) := by
  obtain ⟨w,hw⟩ := S.factor hv
  cases w with
  | nil => have := hw.2; simp at this; omega
  | cons z w => exact ⟨z,w,hw⟩

theorem zAppend {u w : Int} {l m : List Int} (a : S.Z u l) (b : S.Z w m) : S.Z (u+w) (l++m) :=
  ⟨fun z h => (List.mem_append.mp h).elim (a.1 z) (b.1 z), by rw [sumAppend,a.2,b.2]⟩

/-- A divisor `x+y` of an element with a unique factorization is rigid. -/
theorem uniqueDvdRigid119 (un : S.UniqueF v) (hx : S.Atom x) (hy : S.Atom y)
    (dv : S.mem (v-(x+y))) : S.RigidNG x y := by
  intro u w hu hw pu pw e
  obtain ⟨rest,hr⟩ := S.factor dv
  obtain ⟨z,l,hz⟩ := S.factorPos hu pu
  obtain ⟨z',l',hz'⟩ := S.factorPos hw pw
  have xy : S.Z (x+y) [x,y] := ⟨by intro i hi; simp at hi; rcases hi with h|h <;> subst h <;> assumption,
    by simp⟩
  have one := S.zAppend xy hr
  have two := S.zAppend (S.zAppend hz hz') hr
  rw [show x+y+(v-(x+y))=v by omega] at one
  rw [show u+w+(v-(x+y))=v by omega] at two
  have p := (List.perm_append_right_iff rest).mp (un _ _ two one)
  -- (z::l)++(z'::l') is a permutation of [x,y]
  have len := p.length_eq
  simp at len
  have l0 : l=[] := by cases l with | nil => rfl | cons _ _ => simp at len; omega
  have l0' : l'=[] := by cases l' with | nil => rfl | cons _ _ => simp at len; omega
  subst l0; subst l0'
  have zu : u=z := by have := hz.2; simpa using this.symm
  have m : z ∈ [x,y] := p.mem_iff.mp (by simp)
  simp at m
  omega

/-- The residual atoms of the exchange frame. -/
theorem residual119 (e : S.Ex119 c k g a b d) {z : Int} (hz : S.Atom z) (zc : z≠c) (zk : z≠k) :
    z=a ∨ z=b ∨ z=d := by
  rcases e.frame.gen z hz with h|h|h|h|h
  · exact .inl h
  · exact (zc h).elim
  · exact (zk h).elim
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- Exchange shortcut: the three residual pair sums cannot all be rigid. -/
theorem exchangeRigid119 (e : S.Ex119 c k g a b d)
    (ab : S.RigidNG a b) (ad : S.RigidNG a d) (bd : S.RigidNG b d) : False := by
  obtain ⟨x,y,r,hx,hy,hr,xy,xc,xk,yc,yk,rx,ry,u⟩ := e.exch
  have nr := S.usesNotRigid119 hx hy hr rx ry u
  rcases S.residual119 e hx xc xk with h|h|h <;> rcases S.residual119 e hy yc yk with j|j|j <;>
    subst h <;> subst j
  all_goals first
    | exact xy rfl
    | exact nr ab | exact nr ad | exact nr bd
    | exact nr (S.rigidSymm119 ab) | exact nr (S.rigidSymm119 ad) | exact nr (S.rigidSymm119 bd)

/-- Exchange shortcut in the form used by E10 (Docs 9, 10, 11, 15, 16, 18, 20,
26): if each residual pair sum divides an element with a unique factorization,
the exchange setting is contradictory. -/
theorem pairsClose119 (e : S.Ex119 c k g a b d) {u v w : Int}
    (uu : S.UniqueF u) (uv : S.UniqueF v) (uw : S.UniqueF w)
    (du : S.mem (u-(a+b))) (dv : S.mem (v-(a+d))) (dw : S.mem (w-(b+d))) : False :=
  S.exchangeRigid119 e
    (S.uniqueDvdRigid119 uu e.frame.hi e.frame.hj du)
    (S.uniqueDvdRigid119 uv e.frame.hi e.frame.hk dv)
    (S.uniqueDvdRigid119 uw e.frame.hj e.frame.hk dw)
end P20.NS
