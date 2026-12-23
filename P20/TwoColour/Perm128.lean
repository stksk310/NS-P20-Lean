module

public import P20.TwoColour.Bridge128

@[expose] public section

/-! E128: the renaming between the frames of two single-column colours. -/
namespace P20.Chk
open P20 P20.NS

theorem perm5L : ∀ a ∈ [0, 1, 2, 3, 4], ∀ b ∈ [0, 1, 2, 3, 4], ∀ c ∈ [0, 1, 2, 3, 4],
    ∀ d ∈ [0, 1, 2, 3, 4], ∀ e ∈ [0, 1, 2, 3, 4],
    (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e) → b ≠ 1 →
    [a, b, c, d, e] ∈ P96 := by
  decide +kernel

theorem lt5 (a : Nat) (h : a < 5) : a ∈ [0, 1, 2, 3, 4] := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;> simp

theorem perm5 (a : Nat) (ha : a < 5) (b : Nat) (hb : b < 5) (c : Nat) (hc : c < 5) (d : Nat) (hd : d < 5)
    (e : Nat) (he : e < 5)
    (h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e) (h1 : b ≠ 1) :
    [a, b, c, d, e] ∈ P96 :=
  perm5L a (lt5 a ha) b (lt5 b hb) c (lt5 c hc) d (lt5 d hd) e (lt5 e he) h h1

theorem invFacts : ∀ perm ∈ P96, invP perm ∈ P96 ∧
    ∀ c, c < 5 → perm.getD ((invP perm).getD c 0) 0 = c := by
  decide +kernel

def permOf (L : List Int) (B : Nat → Int) : List Nat := [0, 1, 2, 3, 4].map fun c => L.idxOf (B c)

theorem getD_idxOf (l : List Int) (y : Int) (h : y ∈ l) : l.getD (l.idxOf y) 0 = y := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [List.idxOf_cons]
    by_cases e : b = y
    · subst e; simp
    · have hb : (b == y) = false := by simp [e]
      rw [hb]
      simp only [Bool.false_eq_true, if_false, List.getD_cons_succ]
      apply ih
      rcases List.mem_cons.mp h with h | h
      · exact absurd h.symm e
      · exact h

variable {S : NS}

theorem frameInj {a x i j k : Int} (f : S.Frame a x i j k) (s t : Nat) (hs : s < 5) (ht : t < 5)
    (h : atomF a x i j k s = atomF a x i j k t) : s = t := by
  have nd := f.nd
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or] at nd
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
  simp only [atomF, List.getD_cons_zero, List.getD_cons_succ] at h <;> omega

theorem frameAtom {a x i j k : Int} (f : S.Frame a x i j k) (s : Nat) (hs : s < 5) :
    S.Atom (atomF a x i j k s) := by
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact f.ha
  · exact f.hx
  · exact f.hi
  · exact f.hj
  · exact f.hk

theorem permFrames {a x i j k a2 x2 i2 j2 k2 : Int} (f1 : S.Frame a x i j k) (f2 : S.Frame a2 x2 i2 j2 k2)
    (hx : x2 ≠ x) :
    permOf [a, x, i, j, k] (atomF a2 x2 i2 j2 k2) ∈ P96 ∧
      ∀ c, c < 5 → atomF a2 x2 i2 j2 k2 c =
        atomF a x i j k ((permOf [a, x, i, j, k] (atomF a2 x2 i2 j2 k2)).getD c 0) := by
  have mem : ∀ s, s < 5 → atomF a2 x2 i2 j2 k2 s ∈ [a, x, i, j, k] := by
    intro s hs
    rcases f1.gen _ (frameAtom f2 s hs) with h|h|h|h|h <;> rw [h] <;> simp
  have idx : ∀ s, s < 5 → [a, x, i, j, k].idxOf (atomF a2 x2 i2 j2 k2 s) < 5 :=
    fun s hs => List.idxOf_lt_length_of_mem (mem s hs)
  have back : ∀ s, s < 5 →
      atomF a x i j k ([a, x, i, j, k].idxOf (atomF a2 x2 i2 j2 k2 s)) = atomF a2 x2 i2 j2 k2 s := by
    intro s hs
    have hm := mem s hs
    generalize atomF a2 x2 i2 j2 k2 s = y at hm ⊢
    exact getD_idxOf _ y hm
  have ne : ∀ s t, s < 5 → t < 5 → s ≠ t →
      [a, x, i, j, k].idxOf (atomF a2 x2 i2 j2 k2 s) ≠ [a, x, i, j, k].idxOf (atomF a2 x2 i2 j2 k2 t) := by
    intro s t hs ht hst e
    apply hst
    apply frameInj f2 s t hs ht
    rw [← back s hs, ← back t ht, e]
  have g : ∀ c, c < 5 → (permOf [a, x, i, j, k] (atomF a2 x2 i2 j2 k2)).getD c 0 =
      [a, x, i, j, k].idxOf (atomF a2 x2 i2 j2 k2 c) := by
    intro c hc
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;> rfl
  refine ⟨?_, fun c hc => by rw [g c hc, back c hc]⟩
  have h1 : [a, x, i, j, k].idxOf (atomF a2 x2 i2 j2 k2 1) ≠ 1 := by
    intro e
    have := back 1 (by omega)
    rw [e] at this
    exact hx (by simpa [atomF] using this.symm)
  exact perm5 _ (idx 0 (by omega)) _ (idx 1 (by omega)) _ (idx 2 (by omega)) _ (idx 3 (by omega))
    _ (idx 4 (by omega))
    ⟨ne 0 1 (by omega) (by omega) (by omega), ne 0 2 (by omega) (by omega) (by omega),
     ne 0 3 (by omega) (by omega) (by omega), ne 0 4 (by omega) (by omega) (by omega),
     ne 1 2 (by omega) (by omega) (by omega), ne 1 3 (by omega) (by omega) (by omega),
     ne 1 4 (by omega) (by omega) (by omega), ne 2 3 (by omega) (by omega) (by omega),
     ne 2 4 (by omega) (by omega) (by omega), ne 3 4 (by omega) (by omega) (by omega)⟩ h1

end P20.Chk
