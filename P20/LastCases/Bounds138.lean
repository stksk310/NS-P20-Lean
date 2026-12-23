module

public import P20.LastCases.PairReal138

@[expose] public section

/-!
# E138N Bounds138: the central colour's cells lie within the bounds transferred from both colours
-/
namespace P20.E138
open P20 P20.NS P20.Chk202 P20.Builder202

variable {S : NS}

/-- bounds from both colours on the central colour's ten cells are compatible (shift 0 or 5) -/
def bndShift (lA hA lB hB : List Nat) (sh : Nat) : Bool :=
  (List.range 10).all fun c =>
    maskSubEq (maskOr (getAtD lA c 0) (getAtD lB ((c + sh) % 10) 0))
      (maskAnd (getAtD hA c 0) (getAtD hB ((c + sh) % 10) 0)) &&
    maskAnd (getAtD hA c 0) (getAtD hB ((c + sh) % 10) 0) != 0

def bndOK (wA wB : List (List Nat)) (pm : List Nat) : Bool :=
  let a := transfer10 wA
  let b := transfer10 wB
  let lB := translateMasks10 b.1 pm
  let hB := translateMasks10 b.2 pm
  bndShift a.1 a.2 lB hB 0 || bndShift a.1 a.2 lB hB 5

/-- the neighbour cell values of a realized family, in its own frame -/
def nbV (r s a x i j k : Int) (c : Nat) : Int := (if c < 5 then r else s) + atomOf a x i j k (c % 5)

theorem maskOr_or {a b z : Nat} (hz : z < 5) : hasBit (maskOr a b) z = true ↔ hasBit a z = true ∨ hasBit b z = true := by
  rw [hasBit_maskOr hz, Bool.or_eq_true]

theorem maskAnd_and {a b z : Nat} (hz : z < 5) : hasBit (maskAnd a b) z = true ↔ hasBit a z = true ∧ hasBit b z = true := by
  rw [hasBit_maskAnd hz, Bool.and_eq_true]

theorem getAt_drop {α : Type} : ∀ (l : List α) (n c : Nat), getAt (l.drop n) c = getAt l (n + c)
  | [], n, c => by cases n <;> rfl
  | _ :: _, 0, c => by simp
  | _ :: l, n + 1, c => by
    rw [List.drop_succ_cons, getAt_drop l n c, show n + 1 + c = (n + c) + 1 by omega]; rfl

theorem getAtD_drop {α : Type} (l : List α) (n c : Nat) (d : α) : getAtD (l.drop n) c d = getAtD l (n + c) d := by
  unfold getAtD; rw [getAt_drop]

theorem list_eq_getAtD : ∀ {xs ys : List Nat}, xs.length = ys.length →
    (∀ c < xs.length, getAtD xs c 0 = getAtD ys c 0) → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, h => by
    have h0 := h 0 (by simp)
    have := list_eq_getAtD (xs := xs) (ys := ys) (by simpa using hl) (fun c hc => h (c + 1) (by simp; omega))
    simp only [getAtD, getAt] at h0
    rw [h0, this]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem getAtD_map {α β : Type} (f : α → β) : ∀ (xs : List α) (c : Nat) (d : α), c < xs.length →
    getAtD (xs.map f) c (f d) = f (getAtD xs c d)
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, c + 1, d, h => by
    show getAtD (xs.map f) c (f d) = f (getAtD xs c d)
    exact getAtD_map f xs c d (by simp at h; omega)

/-- transferred bounds of a realized family: the neighbour's real supports lie between them -/
theorem tr_bounds {a x i j k p q r s : Int} {tab : List Nat} {sp : Nat} {ws : List (List Nat)} {md : Bool}
    (R : SingleRealized S a x i j k p q r s tab sp ws 1 md)
    (hU : ∀ c < 10, wordsUnion (getAtD ws c []) = getAtD tab c 0) :
    ∀ c < 10, ∀ z < 5,
      (hasBit (getAtD (transfer10 ws).1 c 0) z = true → S.Uses (nbV r s a x i j k c) (atomOf a x i j k z)) ∧
      (S.Uses (nbV r s a x i j k c) (atomOf a x i j k z) → hasBit (getAtD (transfer10 ws).2 c 0) z = true) := by
  have ht : ws.map wordsUnion = tab := by
    apply list_eq_getAtD (by rw [List.length_map, R.hwordsLen, R.htabLen])
    intro c hc
    rw [List.length_map, R.hwordsLen] at hc
    rw [← hU c hc, show (0 : Nat) = wordsUnion [] from rfl, getAtD_map _ _ _ _ (by rw [R.hwordsLen]; exact hc)]
  have hs := computeSupport20_sound R
  simp only [Nat.beq] at hs
  obtain ⟨hl, hh, _, hlo, hhi⟩ := hs
  intro c hc z hz
  have e1 : getAtD (transfer10 ws).1 c 0 = getAtD (computeSupport20 tab ws false).1 (c + 10) 0 := by
    unfold transfer10; rw [ht, getAtD_drop, Nat.add_comm]
  have e2 : getAtD (transfer10 ws).2 c 0 = getAtD (computeSupport20 tab ws false).2 (c + 10) 0 := by
    unfold transfer10; rw [ht, getAtD_drop, Nat.add_comm]
  have hv : pfOf4 p q r s ((c + 10) / 5) + atomOf a x i j k ((c + 10) % 5) = nbV r s a x i j k c := by
    unfold nbV
    rcases (by omega : c < 5 ∨ 5 ≤ c) with h | h
    · rw [if_pos h, show (c + 10) / 5 = 2 by omega, show (c + 10) % 5 = c % 5 by omega]; rfl
    · rw [if_neg (by omega), show (c + 10) / 5 = 3 by omega, show (c + 10) % 5 = c % 5 by omega]; rfl
  rw [e1, e2, ← hv]
  exact ⟨hlo (c + 10) (by omega) z hz, hhi (c + 10) (by omega) z hz⟩

section
variable {a x i j k p q r s a' x' i' j' k' p' q' r' s' : Int} {tabA tabB : List Nat} {spA spB : Nat}
  {wA wB : List (List Nat)} {pm : List Nat} {md : Bool}
  (RA : SingleRealized S a x i j k p q r s tabA spA wA 1 md)
  (RB : SingleRealized S a' x' i' j' k' p' q' r' s' tabB spB wB 1 false)
  (hpm : pm ∈ perms120)
  (hfr : ∀ z < 5, atomOf a' x' i' j' k' z = atomOf a x i j k (getAtD pm z 9))
  (hUA : ∀ c < 10, wordsUnion (getAtD wA c []) = getAtD tabA c 0)
  (hUB : ∀ c < 10, wordsUnion (getAtD wB c []) = getAtD tabB c 0)
include RA RB hpm hfr hUA hUB

omit RA hUA in
/-- B's transferred bounds, moved to A's frame -/
theorem trB_bounds : ∀ d < 10, ∀ z < 5,
    (hasBit (getAtD (translateMasks10 (transfer10 wB).1 pm) d 0) z = true →
      S.Uses ((if d < 5 then r' else s') + atomOf a x i j k (d % 5)) (atomOf a x i j k z)) ∧
    (S.Uses ((if d < 5 then r' else s') + atomOf a x i j k (d % 5)) (atomOf a x i j k z) →
      hasBit (getAtD (translateMasks10 (transfer10 wB).2 pm) d 0) z = true) := by
  have inv := perm_inv pm hpm
  have hB : ∀ h < 5, atomOf a' x' i' j' k' (invPerm pm h) = atomOf a x i j k h := by
    intro h hh; rw [hfr _ (inv h hh).1, (inv h hh).2.1]
  intro d hd z hz
  have hi := (inv (d % 5) (by omega)).1
  have hc : 5 * (d / 5) + invPerm pm (d % 5) < 10 := by omega
  have hv : nbV r' s' a' x' i' j' k' (5 * (d / 5) + invPerm pm (d % 5)) =
      (if d < 5 then r' else s') + atomOf a x i j k (d % 5) := by
    unfold nbV
    rw [show (5 * (d / 5) + invPerm pm (d % 5)) % 5 = invPerm pm (d % 5) by omega, hB _ (by omega)]
    rcases (by omega : d < 5 ∨ 5 ≤ d) with h | h
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg (by omega)]
  have tb := tr_bounds RB hUB _ hc (invPerm pm z) (inv z hz).1
  rw [hv, hB z hz] at tb
  rw [translateM_cell _ _ hd, translateM_cell _ _ hd, perm_map hpm _ hz, perm_map hpm _ hz]
  exact tb

/-- **bounds are compatible** when the two neighbours are one colour -/
theorem bnd_sound (hrs : r + s = S.F) (hrs' : r' + s' = S.F) (hC : r' = r ∨ r' = s) :
    bndOK wA wB pm = true := by
  have hr := RA.hr; have hs := RA.hs
  have key : ∀ sh, (sh = 0 ∨ sh = 5) → (∀ c < 10, (if c < 5 then r else s) =
      (if (c + sh) % 10 < 5 then r' else s')) → bndShift (transfer10 wA).1 (transfer10 wA).2
        (translateMasks10 (transfer10 wB).1 pm) (translateMasks10 (transfer10 wB).2 pm) sh = true := by
    intro sh h05 hsh
    unfold bndShift
    apply List.all_eq_true.mpr
    intro c hc
    have hc := List.mem_range.mp hc
    have hd : (c + sh) % 10 < 10 := Nat.mod_lt _ (by omega)
    have hm : ((c + sh) % 10) % 5 = c % 5 := by
      rcases h05 with h | h <;> subst h <;> omega
    have tA := tr_bounds RA hUA c hc
    have tB := trB_bounds RB hpm hfr hUB _ hd
    have hval : nbV r s a x i j k c = (if (c + sh) % 10 < 5 then r' else s') + atomOf a x i j k ((c + sh) % 10 % 5) := by
      unfold nbV; rw [hsh c hc, hm]
    simp only [Bool.and_eq_true, bne_iff_ne]
    constructor
    · apply maskSubEq_iff.mpr
      intro z hz hb
      rw [maskOr_or hz] at hb
      have hu : S.Uses (nbV r s a x i j k c) (atomOf a x i j k z) := by
        rcases hb with hb | hb
        · exact (tA z hz).1 hb
        · rw [hval]; exact (tB z hz).1 hb
      rw [maskAnd_and hz]
      exact ⟨(tA z hz).2 hu, (tB z hz).2 (by rw [← hval]; exact hu)⟩
    · intro h0
      have hP : S.P (if c < 5 then r else s) := by split <;> assumption
      obtain ⟨z, hz, hu⟩ := exists_atom_uses202 RA.fr hP (atomOf_atom RA.fr (c % 5) (by omega))
      have hb : hasBit (maskAnd _ _) z = true := (maskAnd_and hz).mpr
        ⟨(tA z hz).2 hu, (tB z hz).2 (by rw [← hval]; exact hu)⟩
      rw [h0] at hb
      rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) with rfl | rfl | rfl | rfl | rfl <;> simp [hasBit] at hb
  unfold bndOK
  simp only [Bool.or_eq_true]
  rcases hC with h | h
  · refine .inl (key 0 (.inl rfl) fun c hc => ?_)
    rw [Nat.add_zero, Nat.mod_eq_of_lt hc]
    split <;> omega
  · refine .inr (key 5 (.inr rfl) fun c hc => ?_)
    rcases (by omega : c < 5 ∨ 5 ≤ c) with h' | h'
    · rw [if_pos h', if_neg (by omega)]; omega
    · rw [if_neg (by omega), if_pos (by omega)]; omega

end
end P20.E138
