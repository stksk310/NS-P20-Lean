module

public import P20.LastCases.Bridge138

@[expose] public section

/-!
# E138N Pair138: two one-mark-one-edge colours in one frame (perm translation)
-/
namespace P20.E138
open P20 P20.NS P20.Chk202 P20.Builder202

/-- all permutations of the five atom indices -/
def perms120 : List (List Nat) := [
  [0, 1, 2, 3, 4],
  [0, 1, 2, 4, 3],
  [0, 1, 3, 2, 4],
  [0, 1, 3, 4, 2],
  [0, 1, 4, 2, 3],
  [0, 1, 4, 3, 2],
  [0, 2, 1, 3, 4],
  [0, 2, 1, 4, 3],
  [0, 2, 3, 1, 4],
  [0, 2, 3, 4, 1],
  [0, 2, 4, 1, 3],
  [0, 2, 4, 3, 1],
  [0, 3, 1, 2, 4],
  [0, 3, 1, 4, 2],
  [0, 3, 2, 1, 4],
  [0, 3, 2, 4, 1],
  [0, 3, 4, 1, 2],
  [0, 3, 4, 2, 1],
  [0, 4, 1, 2, 3],
  [0, 4, 1, 3, 2],
  [0, 4, 2, 1, 3],
  [0, 4, 2, 3, 1],
  [0, 4, 3, 1, 2],
  [0, 4, 3, 2, 1],
  [1, 0, 2, 3, 4],
  [1, 0, 2, 4, 3],
  [1, 0, 3, 2, 4],
  [1, 0, 3, 4, 2],
  [1, 0, 4, 2, 3],
  [1, 0, 4, 3, 2],
  [1, 2, 0, 3, 4],
  [1, 2, 0, 4, 3],
  [1, 2, 3, 0, 4],
  [1, 2, 3, 4, 0],
  [1, 2, 4, 0, 3],
  [1, 2, 4, 3, 0],
  [1, 3, 0, 2, 4],
  [1, 3, 0, 4, 2],
  [1, 3, 2, 0, 4],
  [1, 3, 2, 4, 0],
  [1, 3, 4, 0, 2],
  [1, 3, 4, 2, 0],
  [1, 4, 0, 2, 3],
  [1, 4, 0, 3, 2],
  [1, 4, 2, 0, 3],
  [1, 4, 2, 3, 0],
  [1, 4, 3, 0, 2],
  [1, 4, 3, 2, 0],
  [2, 0, 1, 3, 4],
  [2, 0, 1, 4, 3],
  [2, 0, 3, 1, 4],
  [2, 0, 3, 4, 1],
  [2, 0, 4, 1, 3],
  [2, 0, 4, 3, 1],
  [2, 1, 0, 3, 4],
  [2, 1, 0, 4, 3],
  [2, 1, 3, 0, 4],
  [2, 1, 3, 4, 0],
  [2, 1, 4, 0, 3],
  [2, 1, 4, 3, 0],
  [2, 3, 0, 1, 4],
  [2, 3, 0, 4, 1],
  [2, 3, 1, 0, 4],
  [2, 3, 1, 4, 0],
  [2, 3, 4, 0, 1],
  [2, 3, 4, 1, 0],
  [2, 4, 0, 1, 3],
  [2, 4, 0, 3, 1],
  [2, 4, 1, 0, 3],
  [2, 4, 1, 3, 0],
  [2, 4, 3, 0, 1],
  [2, 4, 3, 1, 0],
  [3, 0, 1, 2, 4],
  [3, 0, 1, 4, 2],
  [3, 0, 2, 1, 4],
  [3, 0, 2, 4, 1],
  [3, 0, 4, 1, 2],
  [3, 0, 4, 2, 1],
  [3, 1, 0, 2, 4],
  [3, 1, 0, 4, 2],
  [3, 1, 2, 0, 4],
  [3, 1, 2, 4, 0],
  [3, 1, 4, 0, 2],
  [3, 1, 4, 2, 0],
  [3, 2, 0, 1, 4],
  [3, 2, 0, 4, 1],
  [3, 2, 1, 0, 4],
  [3, 2, 1, 4, 0],
  [3, 2, 4, 0, 1],
  [3, 2, 4, 1, 0],
  [3, 4, 0, 1, 2],
  [3, 4, 0, 2, 1],
  [3, 4, 1, 0, 2],
  [3, 4, 1, 2, 0],
  [3, 4, 2, 0, 1],
  [3, 4, 2, 1, 0],
  [4, 0, 1, 2, 3],
  [4, 0, 1, 3, 2],
  [4, 0, 2, 1, 3],
  [4, 0, 2, 3, 1],
  [4, 0, 3, 1, 2],
  [4, 0, 3, 2, 1],
  [4, 1, 0, 2, 3],
  [4, 1, 0, 3, 2],
  [4, 1, 2, 0, 3],
  [4, 1, 2, 3, 0],
  [4, 1, 3, 0, 2],
  [4, 1, 3, 2, 0],
  [4, 2, 0, 1, 3],
  [4, 2, 0, 3, 1],
  [4, 2, 1, 0, 3],
  [4, 2, 1, 3, 0],
  [4, 2, 3, 0, 1],
  [4, 2, 3, 1, 0],
  [4, 3, 0, 1, 2],
  [4, 3, 0, 2, 1],
  [4, 3, 1, 0, 2],
  [4, 3, 1, 2, 0],
  [4, 3, 2, 0, 1],
  [4, 3, 2, 1, 0]]

theorem perm_map32 : ∀ pm ∈ perms120, ∀ m < 32, ∀ z < 5,
    hasBit (maskMapPerm pm m) z = hasBit m (invPerm pm z) := by decide +kernel

theorem perm_inv : ∀ pm ∈ perms120, ∀ z < 5,
    invPerm pm z < 5 ∧ getAtD pm (invPerm pm z) 9 = z ∧ getAtD pm z 9 < 5 ∧
      invPerm pm (getAtD pm z 9) = z := by decide +kernel

theorem hasBit_mod32 (m z : Nat) (hz : z < 5) : hasBit m z = hasBit (m % 32) z := by
  rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) with rfl | rfl | rfl | rfl | rfl
  · show Nat.beq (m % 2) 1 = Nat.beq (m % 32 % 2) 1; congr 1; omega
  · show Nat.beq (m / 2 % 2) 1 = Nat.beq (m % 32 / 2 % 2) 1; congr 1; omega
  · show Nat.beq (m / 4 % 2) 1 = Nat.beq (m % 32 / 4 % 2) 1; congr 1; omega
  · show Nat.beq (m / 8 % 2) 1 = Nat.beq (m % 32 / 8 % 2) 1; congr 1; omega
  · show Nat.beq (m / 16 % 2) 1 = Nat.beq (m % 32 / 16 % 2) 1; congr 1; omega

theorem mapPerm_mod (pm : List Nat) (m : Nat) : maskMapPerm pm m = maskMapPerm pm (m % 32) := by
  unfold maskMapPerm
  rw [hasBit_mod32 m 0 (by omega), hasBit_mod32 m 1 (by omega), hasBit_mod32 m 2 (by omega),
    hasBit_mod32 m 3 (by omega), hasBit_mod32 m 4 (by omega)]

theorem perm_map {pm : List Nat} (hpm : pm ∈ perms120) (m : Nat) {z : Nat} (hz : z < 5) :
    hasBit (maskMapPerm pm m) z = hasBit m (invPerm pm z) := by
  rw [mapPerm_mod, perm_map32 pm hpm _ (Nat.mod_lt _ (by omega)) z hz,
    ← hasBit_mod32 _ _ (perm_inv pm hpm z hz).1]


theorem perm_lt : ∀ pm ∈ perms120, ∀ m, maskMapPerm pm m < 32 := by
  intro pm _ m; unfold maskMapPerm; exact maskOr_lt32 _ _

theorem perm_pop : ∀ pm ∈ perms120, ∀ m < 32, maskPop (maskMapPerm pm m) = maskPop m := by
  decide +kernel

theorem hasBit_wordsUnion {z : Nat} (hz : z < 5) :
    ∀ ws : List Nat, hasBit (wordsUnion ws) z = true ↔ ∃ w ∈ ws, hasBit w z = true
  | [] => by
    simp only [wordsUnion, List.not_mem_nil, false_and, exists_false, iff_false]
    rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) with rfl | rfl | rfl | rfl | rfl <;> decide
  | w :: ws => by
    simp only [wordsUnion, hasBit_maskOr hz, Bool.or_eq_true, hasBit_wordsUnion hz ws,
      List.mem_cons, exists_eq_or_imp]

theorem translate_cell (ws : List (List Nat)) (pm : List Nat) {d : Nat} (hd : d < 10) :
    getAtD (translateWords10 ws pm) d [] =
      (getAtD ws (5 * (d / 5) + invPerm pm (d % 5)) []).map (maskMapPerm pm) := by
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem translate_len (ws : List (List Nat)) (pm : List Nat) : (translateWords10 ws pm).length = 10 := rfl

theorem translateM_cell (ms : List Nat) (pm : List Nat) {d : Nat} (hd : d < 10) :
    getAtD (translateMasks10 ms pm) d 0 = maskMapPerm pm (getAtD ms (5 * (d / 5) + invPerm pm (d % 5)) 0) := by
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem union_map {pm : List Nat} (hpm : pm ∈ perms120) {z : Nat} (hz : z < 5) (ws : List Nat) :
    hasBit (wordsUnion (ws.map (maskMapPerm pm))) z = hasBit (wordsUnion ws) (invPerm pm z) := by
  have hi := (perm_inv pm hpm z hz).1
  apply Bool.eq_iff_iff.mpr
  rw [hasBit_wordsUnion hz, hasBit_wordsUnion hi]
  constructor
  · rintro ⟨w', hw', hb⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
    exact ⟨w, hw, by rw [← perm_map hpm w hz]; exact hb⟩
  · rintro ⟨w, hw, hb⟩
    exact ⟨maskMapPerm pm w, List.mem_map.mpr ⟨w, hw, rfl⟩, by rw [perm_map hpm w hz]; exact hb⟩

end P20.E138
