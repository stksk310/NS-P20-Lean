module

public import P20.Checker.Builder202

@[expose] public section

/-!
# E138N Cert138: grouped single-colour certificates

A certificate group is a table with a list of `(split, words, stage, steps)`.  `groupOK` checks
every certificate of every group with `checkSingleCase`; `lookupS` finds the certificate of a
family, and `lookupS_sound` turns a found certificate into a checked one.
-/
namespace P20.E138
open P20.Chk202 P20.Builder202

abbrev SCert := Nat × List (List Nat) × Nat × List Step
abbrev Group := List Nat × List SCert

def groupOK (isMid : Bool) (g : List Group) : Bool :=
  g.all (fun e => e.2.all (fun c => checkSingleCase e.1 c.1 c.2.1 c.2.2.1 isMid c.2.2.2))

/-- the stage of the certificate of a family, if any -/
def lookupS (g : List Group) (tab : List Nat) (sp : Nat) (ws : List (List Nat)) : Option Nat :=
  match g.find? (fun e => e.1 == tab) with
  | none => none
  | some e => (e.2.find? (fun c => c.1 == sp && c.2.1 == ws)).map (fun c => c.2.2.1)

theorem groupOK_append (m : Bool) (g h : List Group) :
    groupOK m (g ++ h) = (groupOK m g && groupOK m h) := by
  unfold groupOK; exact List.all_append

theorem lookupS_sound {m : Bool} {g : List Group} (hok : groupOK m g = true) {tab : List Nat} {sp : Nat}
    {ws : List (List Nat)} {st : Nat} (h : lookupS g tab sp ws = some st) :
    ∃ steps, checkSingleCase tab sp ws st m steps = true := by
  unfold lookupS at h
  split at h
  · cases h
  · rename_i e he
    have hm := List.mem_of_find?_eq_some he
    have ht := List.find?_some he
    have ht : e.1 = tab := by simpa using ht
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    have hcm := List.mem_of_find?_eq_some hc
    have hck := List.find?_some hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hck
    unfold groupOK at hok
    have := List.all_eq_true.mp (List.all_eq_true.mp hok e hm) c hcm
    refine ⟨c.2.2.2, ?_⟩
    rw [← ht, ← hck.1, ← hck.2]
    exact this

end P20.E138
