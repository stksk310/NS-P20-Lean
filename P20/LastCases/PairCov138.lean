module

public import P20.LastCases.NN138

@[expose] public section

/-!
# E138N PairCov138: Boolean coverage of one (A, B) pair of survivors
-/
namespace P20.E138
open P20 P20.NS P20.Chk202 P20.Builder202

/-- certificates of one pair: permutation, third-colour placement, trace -/
abbrev PEnt := List Nat × Option (Nat × Nat) × List Step

def findP (cs : List PEnt) (pm : List Nat) (ex : Option (Nat × Nat)) : Option (List Step) :=
  match cs.find? (fun c => c.1 == pm && c.2.1 == ex) with
  | some c => some c.2.2
  | none => none

def chkP (wA wB : List (List Nat)) (cs : List PEnt) (pm : List Nat) (se : Bool) (ex : Option (Nat × Nat)) : Bool :=
  match findP cs pm ex with
  | some st => checkPairCase wA wB pm false se ex st
  | none => false

def notSingle (t : List Nat) (c : Nat) : Bool := (List.range 10).all fun d => maskSingle (getAtD t d 0) != some c

def tailB (wA wB : List (List Nat)) (tA tB : List Nat) (cs : List PEnt) (pm : List Nat) : Bool :=
  (List.range 5).all fun c => (List.range 5).all fun t =>
    c == t || !notSingle tA c || !notSingle (translateMasks10 tB pm) c || chkP wA wB cs pm true (some (c, t))

def covNB (wA wB : List (List Nat)) (tA tB : List Nat) (cs : List PEnt) : Bool :=
  perms120.all fun pm => !pairCond tA tB wA wB pm ||
    chkP wA wB cs pm (samePerms.contains pm) none ||
    (samePerms.contains pm && tailB wA wB tA tB cs pm)

theorem chkP_sound {wA wB : List (List Nat)} {cs : List PEnt} {pm : List Nat} {se : Bool} {ex : Option (Nat × Nat)}
    (h : chkP wA wB cs pm se ex = true) : ∃ st, checkPairCase wA wB pm false se ex st = true := by
  unfold chkP at h
  split at h
  · exact ⟨_, h⟩
  · cases h

theorem notSingle_sound {t : List Nat} {c : Nat} (h : notSingle t c = true) :
    ∀ d < 10, maskSingle (getAtD t d 0) ≠ some c := by
  intro d hd e
  have := List.all_eq_true.mp h d (List.mem_range.mpr hd)
  rw [e] at this; simp at this

theorem covNB_sound {wA wB : List (List Nat)} {tA tB : List Nat} {cs : List PEnt}
    (h : covNB wA wB tA tB cs = true) : ∀ pm ∈ perms120, pairCond tA tB wA wB pm = true →
    (∃ st, checkPairCase wA wB pm false (samePerms.contains pm) none st = true) ∨
    (samePerms.contains pm = true ∧ ∀ c < 5, ∀ t < 5, c ≠ t →
      (∀ d < 10, maskSingle (getAtD tA d 0) ≠ some c) →
      (∀ d < 10, maskSingle (getAtD (translateMasks10 tB pm) d 0) ≠ some c) →
      ∃ st, checkPairCase wA wB pm false true (some (c, t)) st = true) := by
  intro pm hpm hc
  have h1 := List.all_eq_true.mp h pm hpm
  rw [hc] at h1
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at h1
  rcases h1 with h1 | ⟨hs, ht⟩
  · exact .inl (chkP_sound h1)
  · refine .inr ⟨hs, fun c hc t ht' hct nA nB => ?_⟩
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp ht c (List.mem_range.mpr hc)) t (List.mem_range.mpr ht')
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h2
    rcases h2 with ((e | e) | e) | e
    · exact absurd e hct
    · exfalso
      unfold notSingle at e
      have : ∀ d ∈ List.range 10, (maskSingle (getAtD tA d 0) != some c) = true := by
        intro d hd; have := nA d (List.mem_range.mp hd); simpa using this
      rw [List.all_eq_true.mpr this] at e; cases e
    · exfalso
      unfold notSingle at e
      have : ∀ d ∈ List.range 10, (maskSingle (getAtD (translateMasks10 tB pm) d 0) != some c) = true := by
        intro d hd; have := nB d (List.mem_range.mp hd); simpa using this
      rw [List.all_eq_true.mpr this] at e; cases e
    · exact chkP_sound e

/-! ## Coverage without evaluating certificates (certificates are checked one theorem each) -/

def hasE (cs : List PEnt) (pm : List Nat) (ex : Option (Nat × Nat)) : Bool :=
  cs.any fun c => c.1 == pm && c.2.1 == ex

def covB (tA tB : List Nat) (wA wB : List (List Nat)) (cs : List PEnt) : Bool :=
  perms120.all fun pm => !pairCond tA tB wA wB pm || hasE cs pm none ||
    (samePerms.contains pm && (List.range 5).all fun c => (List.range 5).all fun t =>
      c == t || !notSingle tA c || !notSingle (translateMasks10 tB pm) c || hasE cs pm (some (c, t)))

def ValidP (wA wB : List (List Nat)) (cs : List PEnt) : Prop :=
  ∀ c ∈ cs, checkPairCase wA wB c.1 false (samePerms.contains c.1) c.2.1 c.2.2 = true

theorem hasE_sound {wA wB : List (List Nat)} {cs : List PEnt} (hv : ValidP wA wB cs) {pm : List Nat}
    {ex : Option (Nat × Nat)} (h : hasE cs pm ex = true) :
    ∃ st, checkPairCase wA wB pm false (samePerms.contains pm) ex st = true := by
  obtain ⟨c, hc, he⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨h1, h2⟩ := he
  have := hv c hc
  rw [h1, h2] at this
  exact ⟨_, this⟩

theorem covB_sound {wA wB : List (List Nat)} {tA tB : List Nat} {cs : List PEnt}
    (h : covB tA tB wA wB cs = true) (hv : ValidP wA wB cs) : ∀ pm ∈ perms120, pairCond tA tB wA wB pm = true →
    (∃ st, checkPairCase wA wB pm false (samePerms.contains pm) none st = true) ∨
    (samePerms.contains pm = true ∧ ∀ c < 5, ∀ t < 5, c ≠ t →
      (∀ d < 10, maskSingle (getAtD tA d 0) ≠ some c) →
      (∀ d < 10, maskSingle (getAtD (translateMasks10 tB pm) d 0) ≠ some c) →
      ∃ st, checkPairCase wA wB pm false true (some (c, t)) st = true) := by
  intro pm hpm hc
  have h1 := List.all_eq_true.mp h pm hpm
  rw [hc] at h1
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at h1
  rcases h1 with h1 | ⟨hs, ht⟩
  · exact .inl (hasE_sound hv h1)
  · refine .inr ⟨hs, fun c hc t ht' hct nA nB => ?_⟩
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp ht c (List.mem_range.mpr hc)) t (List.mem_range.mpr ht')
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h2
    rcases h2 with ((e | e) | e) | e
    · exact absurd e hct
    · exfalso
      unfold notSingle at e
      have : ∀ d ∈ List.range 10, (maskSingle (getAtD tA d 0) != some c) = true := by
        intro d hd; have := nA d (List.mem_range.mp hd); simpa using this
      rw [List.all_eq_true.mpr this] at e; cases e
    · exfalso
      unfold notSingle at e
      have : ∀ d ∈ List.range 10, (maskSingle (getAtD (translateMasks10 tB pm) d 0) != some c) = true := by
        intro d hd; have := nB d (List.mem_range.mp hd); simpa using this
      rw [List.all_eq_true.mpr this] at e; cases e
    · have := hasE_sound hv e; rw [hs] at this; exact this

/-- `PairCov` from per-pair coverage and per-certificate validity -/
theorem pairCov_of (cs : Nat → Nat → List PEnt)
    (h : ∀ n < survO.length, ∀ b < survO.length, n ≤ b →
      covB (survO.getD n default).1 (survO.getD b default).1 (survO.getD n default).2.2
        (survO.getD b default).2.2 (cs n b) = true ∧
      ValidP (survO.getD n default).2.2 (survO.getD b default).2.2 (cs n b)) : PairCov := by
  intro n hn b hb hnb pm hpm hc
  exact covB_sound (h n hn b hb hnb).1 (h n hn b hb hnb).2 pm hpm hc

end P20.E138
