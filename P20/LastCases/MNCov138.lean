module

public import P20.LastCases.MN138
public import P20.LastCases.PairCov138

@[expose] public section

/-!
# E138N MNCov138: Boolean coverage of one pair (open mid family, thin survivor)
-/
namespace P20.E138
open P20 P20.NS P20.Chk202 P20.Builder202

/-- `isO`: the thin family is one of `survO`, so that different edges have to be covered too -/
def covM (isO : Bool) (tA tB : List Nat) (wA wB : List (List Nat)) (cs : List PEnt) : Bool :=
  perms120.all fun pm => !(samePerms.contains pm || (isO && pairCond tA tB wA wB pm)) || hasE cs pm none ||
    (samePerms.contains pm && (List.range 5).all fun c => (List.range 5).all fun t =>
      c == t || !notSingle tA c || !notSingle (translateMasks10 tB pm) c || hasE cs pm (some (c, t)))

def ValidM (wA wB : List (List Nat)) (cs : List PEnt) : Prop :=
  ∀ c ∈ cs, checkPairCase wA wB c.1 true (samePerms.contains c.1) c.2.1 c.2.2 = true

theorem hasE_soundM {wA wB : List (List Nat)} {cs : List PEnt} (hv : ValidM wA wB cs) {pm : List Nat}
    {ex : Option (Nat × Nat)} (h : hasE cs pm ex = true) :
    ∃ st, checkPairCase wA wB pm true (samePerms.contains pm) ex st = true := by
  obtain ⟨c, hc, he⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  have := hv c hc
  rw [he.1, he.2] at this
  exact ⟨_, this⟩

theorem not_notSingle {t : List Nat} {c : Nat} (h : ∀ d < 10, maskSingle (getAtD t d 0) ≠ some c) :
    notSingle t c = true := by
  unfold notSingle
  apply List.all_eq_true.mpr
  intro d hd
  simpa using h d (List.mem_range.mp hd)

theorem covM_sound {isO : Bool} {tA tB : List Nat} {wA wB : List (List Nat)} {cs : List PEnt}
    (h : covM isO tA tB wA wB cs = true) (hv : ValidM wA wB cs) : ∀ pm ∈ perms120,
    (samePerms.contains pm = true ∨ (isO = true ∧ pairCond tA tB wA wB pm = true)) →
    (∃ st, checkPairCase wA wB pm true (samePerms.contains pm) none st = true) ∨
    (samePerms.contains pm = true ∧ ∀ c < 5, ∀ t < 5, c ≠ t →
      (∀ d < 10, maskSingle (getAtD tA d 0) ≠ some c) →
      (∀ d < 10, maskSingle (getAtD (translateMasks10 tB pm) d 0) ≠ some c) →
      ∃ st, checkPairCase wA wB pm true true (some (c, t)) st = true) := by
  intro pm hpm hc
  have h1 := List.all_eq_true.mp h pm hpm
  have hc' : (samePerms.contains pm || (isO && pairCond tA tB wA wB pm)) = true := by
    rcases hc with h | ⟨h, h'⟩
    · rw [h]; rfl
    · rw [h, h']; simp
  rw [hc'] at h1
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at h1
  rcases h1 with h1 | ⟨hs, ht⟩
  · exact .inl (hasE_soundM hv h1)
  · refine .inr ⟨hs, fun c hc t ht' hct nA nB => ?_⟩
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp ht c (List.mem_range.mpr hc)) t (List.mem_range.mpr ht')
    rw [not_notSingle nA, not_notSingle nB] at h2
    simp only [Bool.not_true, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h2
    rcases h2 with h2 | h2
    · exact absurd h2 hct
    · have := hasE_soundM hv h2; rw [hs] at this; exact this

set_option synthInstance.maxSize 10000 in
set_option synthInstance.maxHeartbeats 0 in
theorem survO_split : ∀ b < survB.length, (survB.getD b default) ∈ survO → Nat.blt b survO.length = true := by
  decide +kernel

/-- `MNCov` from per-pair coverage and per-certificate validity -/
theorem mnCov_of (cs : Nat → Nat → List PEnt)
    (h : ∀ n < survM.length, ∀ b < survB.length,
      covM (Nat.blt b survO.length) (survM.getD n default).1 (survB.getD b default).1 (survM.getD n default).2.2
        (survB.getD b default).2.2 (cs n b) = true ∧
      ValidM (survM.getD n default).2.2 (survB.getD b default).2.2 (cs n b)) : MNCov := by
  intro e he e' he' pm hpm hc
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem he
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem he'
  have hn' : survM.getD n default = survM[n] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
  have hb' : survB.getD b default = survB[b] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]
  have hs := survO_split b hb
  have := h n hn b hb
  rw [hn', hb'] at this
  rw [hb'] at hs
  exact covM_sound this.1 this.2 pm hpm (hc.imp id fun h => ⟨hs h.1, h.2⟩)

end P20.E138
