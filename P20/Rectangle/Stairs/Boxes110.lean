module

public import P20.Rectangle.Stairs.Div110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

structure Coord110 where
  i : Nat
  j : Nat
  h : Nat
  n : Nat

def box110 (i j d : Nat) :=
  (List.range d).flatMap fun h => (List.range (d+1)).map (Coord110.mk i j h)

theorem boxMem110 : Coord110.mk i j h n ∈ box110 I J d ↔ i=I ∧ j=J ∧ h<d ∧ n≤d := by
  unfold box110
  constructor
  · intro g
    obtain ⟨r,e,t⟩ := List.mem_flatMap.mp g
    obtain ⟨s,h0,eq⟩ := List.mem_map.mp t
    cases eq
    simp at e h0
    exact ⟨rfl,rfl,e,by omega⟩
  rintro ⟨rfl,rfl,e,t⟩
  exact List.mem_flatMap.mpr ⟨h,List.mem_range.mpr e,List.mem_map.mpr ⟨n,List.mem_range.mpr (by omega),rfl⟩⟩

theorem boxND110 : (box110 i j d).Nodup := by
  unfold box110 List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro h0 _
    apply List.pairwise_map.mpr
    exact List.nodup_range.imp (by intro u0 v0 ne eq;injection eq;contradiction)
  apply List.nodup_range.imp
  intro h1 h2 ne z1 g1 z2 g2 eq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp g1
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp g2
  injection eq
  contradiction

theorem boxLen110 : (box110 i j d).length=d*(d+1) := by
  have aux (l : List Nat) : (l.flatMap fun h => (List.range (d+1)).map (Coord110.mk i j h)).length =
      l.length*(d+1) := by
    induction l with
    | nil => simp
    | cons h l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,
        List.length_cons,Nat.succ_mul];omega
  unfold box110
  rw [aux,List.length_range]

def stack110 (f : Nat → Nat × Nat × Nat) : Nat → List Coord110
  | 0 => []
  | r+1 => stack110 f r ++ box110 (f r).1 (f r).2.1 (f r).2.2

theorem stackMem110 (f : Nat → Nat × Nat × Nat) :
    Coord110.mk i j h n ∈ stack110 f d ↔
    ∃ r, r<d ∧ i=(f r).1 ∧ j=(f r).2.1 ∧ h<(f r).2.2 ∧ n≤(f r).2.2 := by
  induction d with
  | zero => simp [stack110]
  | succ d ih =>
    rw [stack110,List.mem_append,ih,boxMem110]
    constructor
    · rintro (⟨r,g,s⟩|s)
      · exact ⟨r,by omega,s⟩
      exact ⟨d,by omega,s⟩
    rintro ⟨r,g,s⟩
    by_cases t : r=d
    · subst r;exact .inr s
    exact .inl ⟨r,by omega,s⟩

theorem stackND110 (f : Nat → Nat × Nat × Nat)
    (inj : ∀ r t, r<t → t<d → (f r).1=(f t).1 → (f r).2.1=(f t).2.1 → False) :
    (stack110 f d).Nodup := by
  induction d with
  | zero => simp [stack110]
  | succ d ih =>
    rw [stack110,List.Nodup,List.pairwise_append]
    refine ⟨ih (fun r t g h0 => inj r t g (by omega)),boxND110,?_⟩
    rintro ⟨i,j,h,n⟩ g z t rfl
    obtain ⟨r,lt,h1,h2,_⟩ := (stackMem110 f).mp g
    obtain ⟨h3,h4,_⟩ := boxMem110.mp t
    exact inj r d lt (by omega) (h1.symm.trans h3) (h2.symm.trans h4)
end P20.NS
