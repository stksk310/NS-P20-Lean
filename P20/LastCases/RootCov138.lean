module

public import P20.LastCases.Single138

@[expose] public section

/-!
# E138N RootCov138: `AllRootsOK` from cheap kernel checks

Every group covers all families of its own table (`coverG`), and every enumerated table, or its
`j/k` swap, is the table of some group (looked up by a numeric key).
-/
namespace P20.E138
open P20 P20.NS P20.Chk202 P20.Builder202

/-- a group has a certificate or a survivor entry for every family of its table -/
def coverG (sv : List SKey) (e : Group) : Bool :=
  (famsOf e.1).all (fun f => (e.2.any (fun c => c.1 == f.1 && c.2.1 == f.2)) || sv.contains (e.1, f.1, f.2))

theorem coveredB_of {g : List Group} {sv : List SKey} (hg : g.all (coverG sv) = true) {T : List Nat}
    (hT : T ∈ g.map (·.1)) : coveredB g sv T = true := by
  obtain ⟨e0, he0, h0⟩ := List.mem_map.mp hT
  unfold coveredB lookupS
  cases hf : g.find? (fun e => e.1 == T) with
  | none => exact absurd h0 (by simpa using List.find?_eq_none.mp hf e0 he0)
  | some e =>
    have hm := List.mem_of_find?_eq_some hf
    have ht : e.1 = T := by simpa using List.find?_some hf
    have hc := List.all_eq_true.mp hg e hm
    unfold coverG at hc
    rw [ht] at hc
    apply List.all_eq_true.mpr
    intro f hfm
    have h := List.all_eq_true.mp hc f hfm
    rw [Bool.or_eq_true] at h ⊢
    refine h.imp (fun h => ?_) id
    simpa [Option.isSome_map] using h

def key10 (T : List Nat) : Nat :=
  getAtD T 0 0 + 32 * (getAtD T 1 0 + 32 * (getAtD T 2 0 + 32 * (getAtD T 3 0 + 32 * (getAtD T 4 0 +
  32 * (getAtD T 5 0 + 32 * (getAtD T 6 0 + 32 * (getAtD T 7 0 + 32 * (getAtD T 8 0 + 32 * getAtD T 9 0))))))))

def wfT : List Nat → Bool
  | [a, b, c, d, e, f, g, h, i, j] => Nat.blt a 32 && Nat.blt b 32 && Nat.blt c 32 && Nat.blt d 32 &&
    Nat.blt e 32 && Nat.blt f 32 && Nat.blt g 32 && Nat.blt h 32 && Nat.blt i 32 && Nat.blt j 32
  | _ => false

theorem key_inj {T T' : List Nat} (h : wfT T = true) (h' : wfT T' = true) (e : key10 T = key10 T') : T = T' := by
  unfold wfT at h h'
  split at h
  · split at h'
    · simp only [Bool.and_eq_true, Nat.blt_eq] at h h'
      simp only [key10, getAtD, getAt] at e
      simp only [List.cons.injEq, and_true]
      omega
    · cases h'
  · cases h

def memN (n : Nat) : List Nat → Bool
  | [] => false
  | m :: l => match Nat.beq m n with
    | true => true
    | false => memN n l

theorem memN_iff {n : Nat} : ∀ {l : List Nat}, memN n l = true → n ∈ l
  | m :: l, h => by
    unfold memN at h
    split at h
    · rename_i e; rw [Nat.eq_of_beq_eq_true e]; simp
    · exact List.mem_cons_of_mem _ (memN_iff h)

/-- the keys of an enumerated table and of its swap (`none` if out of bounds) -/
def osKey (os : List Out) : Option (Nat × Nat) :=
  let T := tabOf os
  if boundsB T && wfT T && wfT (swapT T) then some (key10 T, key10 (swapT T)) else none

/-- the table or its swap is a group table -/
def keyHit (ks : List Nat) (k : Option (Nat × Nat)) : Bool :=
  match k with
  | some (m, n) => memN m ks || memN n ks
  | none => false

theorem rootOK_of {g : List Group} {sv : List SKey} {ks : List Nat} (hg : g.all (coverG sv) = true)
    (hw : g.all (fun e => wfT e.1) = true) (hk : g.map (fun e => key10 e.1) = ks) {r : Root} {ls : List (Option (Nat × Nat))}
    (hl : (runRoot r).map osKey = ls) (h : ls.all (keyHit ks) = true) : rootOK g sv r = true := by
  have mem : ∀ T, wfT T = true → memN (key10 T) ks = true → coveredB g sv T = true := by
    intro T hT hm
    rw [← hk] at hm
    obtain ⟨e, he, ek⟩ := List.mem_map.mp (memN_iff hm)
    exact coveredB_of hg (List.mem_map.mpr ⟨e, he, key_inj (List.all_eq_true.mp hw e he) hT ek⟩)
  apply List.all_eq_true.mpr
  intro os hos
  have := List.all_eq_true.mp h (osKey os) (by rw [← hl]; exact List.mem_map_of_mem hos)
  unfold osKey at this
  dsimp only at this
  split at this
  · rename_i hw3
    simp only [Bool.and_eq_true] at hw3
    simp only [keyHit, Bool.or_eq_true] at this
    simp only [Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨hw3.1.1, this.imp (mem _ hw3.1.2) (mem _ hw3.2)⟩
  · cases this

end P20.E138
