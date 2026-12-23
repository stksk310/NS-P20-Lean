module

public import P20.NonAS.Aligned.Walk125

@[expose] public section

/-!
# E125W: the refinement lemma and Theorem B (E122F checkpoints 05–06)

Items are indexed by naturals: `0` is the filler `c` (weight 1, value 0), and
`1..n` are atoms ordered so that the *chain property* holds: the predecessor of
item `i` (weight `X i - 1`, value `H i - 1`) is realised by a bag of items `< i`.
-/
namespace P20.Walk

def wt (X : Nat → Nat) : List Nat → Nat
  | [] => 0
  | i :: B => X i + wt X B
def val (H : Nat → Nat) : List Nat → Nat
  | [] => 0
  | i :: B => H i + val H B

@[simp] theorem wt_nil (X : Nat → Nat) : wt X [] = 0 := rfl
@[simp] theorem wt_cons (X : Nat → Nat) (i : Nat) (B : List Nat) :
    wt X (i :: B) = X i + wt X B := rfl
@[simp] theorem wt_append (X : Nat → Nat) (A B : List Nat) :
    wt X (A ++ B) = wt X A + wt X B := by
  induction A with
  | nil => simp [wt]
  | cons i A ih => simp [wt, ih]; omega
@[simp] theorem val_nil (H : Nat → Nat) : val H [] = 0 := rfl
@[simp] theorem val_cons (H : Nat → Nat) (i : Nat) (B : List Nat) :
    val H (i :: B) = H i + val H B := rfl
@[simp] theorem val_append (H : Nat → Nat) (A B : List Nat) :
    val H (A ++ B) = val H A + val H B := by
  induction A with
  | nil => simp [val]
  | cons i A ih => simp [val, ih]; omega

/-- Items with the chain property (`n` atoms plus the filler `0`). -/
structure Items (X H : Nat → Nat) (n : Nat) : Prop where
  x0 : X 0 = 1
  h0 : H 0 = 0
  chain : ∀ i, 1 ≤ i → i ≤ n → ∃ B : List Nat, (∀ j ∈ B, j < i) ∧
    wt X B + 1 = X i ∧ val H B + 1 = H i

variable {X H : Nat → Nat} {n : Nat}

/-- Bags of types `≤ m`. -/
def Typed (m : Nat) (B : List Nat) : Prop := ∀ j ∈ B, j ≤ m

theorem typed_cons {m i : Nat} {B : List Nat} (h : Typed m (i :: B)) :
    i ≤ m ∧ Typed m B :=
  ⟨h i (by simp), fun j hj => h j (by simp [hj])⟩

theorem typed_append {m : Nat} {A B : List Nat} (hA : Typed m A) (hB : Typed m B) :
    Typed m (A ++ B) := by
  intro j hj
  rcases List.mem_append.mp hj with h | h
  · exact hA j h
  · exact hB j h

theorem typed_mono {m m' : Nat} {B : List Nat} (h : Typed m B) (hm : m ≤ m') :
    Typed m' B := fun j hj => Nat.le_trans (h j hj) hm

theorem typed_nil (m : Nat) : Typed m [] := by intro j hj; simp at hj

/-- The split statement: `N` fits into capacities `a`, `b` after `r` refinements. -/
def Split (X H : Nat → Nat) (m : Nat) (N : List Nat) (a b r : Nat) : Prop :=
  ∃ P Q : List Nat, Typed m P ∧ Typed m Q ∧ wt X P ≤ a ∧ wt X Q ≤ b ∧
    val H N ≤ val H P + val H Q + r

/-- `d' = 0`: exact capacities need at most `m` refinements. -/
theorem split0 (I : Items X H n) : ∀ m, m ≤ n → ∀ N, Typed m N → ∀ a b,
    wt X N ≤ a + b → Split X H m N a b m := by
  intro m
  induction m with
  | zero =>
    intro _ N hN a b _
    refine ⟨[], [], typed_nil _, typed_nil _, by simp, by simp, ?_⟩
    have key : ∀ N : List Nat, Typed 0 N → val H N = 0 := by
      intro N
      induction N with
      | nil => intro _; rfl
      | cons i B ih =>
        intro hN
        obtain ⟨hi, hB⟩ := typed_cons hN
        have : i = 0 := by omega
        simp [this, I.h0, ih hB]
    have : val H N = 0 := key N hN
    simp [this]
  | succ m ihm =>
    intro hmn N
    induction N with
    | nil =>
      intro _ a b _
      exact ⟨[], [], typed_nil _, typed_nil _, by simp, by simp, by simp⟩
    | cons i R ih =>
      intro hN a b hw
      obtain ⟨hi, hR⟩ := typed_cons hN
      by_cases hb : wt X (i :: R) ≤ b
      · exact ⟨[], i :: R, typed_nil _, hN, by simp, hb, by simp⟩
      by_cases ha : X i ≤ a
      · obtain ⟨P, Q, hP, hQ, hPa, hQb, hv⟩ := ih hR (a - X i) b (by simp at hw; omega)
        refine ⟨i :: P, Q, ?_, hQ, ?_, hQb, ?_⟩
        · intro j hj
          simp at hj
          rcases hj with h | h
          · omega
          · exact hP j h
        · simp; omega
        · simp; omega
      · have hi0 : i ≠ 0 := by
          intro h0; subst h0; have := I.x0; simp at hb hw; omega
        obtain ⟨B, hBlt, hBw, hBv⟩ := I.chain i (by omega) (by omega)
        have hBt : Typed m B := fun j hj => by have := hBlt j hj; omega
        obtain ⟨P, Q, hP, hQ, hPa, hQb, hv⟩ :=
          ihm (by omega) B hBt a (X i - 1 - a) (by omega)
        refine ⟨P, Q ++ R, typed_mono hP (by omega),
          typed_append (typed_mono hQ (by omega)) hR, hPa, ?_, ?_⟩
        · simp at hw ⊢; omega
        · simp; omega

/-- `d' = 1`: one unit of slack, still at most `m` refinements. -/
theorem split1 (I : Items X H n) : ∀ m, m ≤ n → ∀ N, Typed m N → ∀ a b,
    wt X N ≤ a + b + 1 → Split X H m N a b m := by
  intro m hmn N
  induction N with
  | nil =>
    intro _ a b _
    exact ⟨[], [], typed_nil _, typed_nil _, by simp, by simp, by simp⟩
  | cons i R ih =>
    intro hN a b hw
    obtain ⟨hi, hR⟩ := typed_cons hN
    by_cases hb : wt X (i :: R) ≤ b
    · exact ⟨[], i :: R, typed_nil _, hN, by simp, hb, by simp⟩
    by_cases ha : X i ≤ a
    · obtain ⟨P, Q, hP, hQ, hPa, hQb, hv⟩ := ih hR (a - X i) b (by simp at hw; omega)
      refine ⟨i :: P, Q, ?_, hQ, ?_, hQb, ?_⟩
      · intro j hj
        simp at hj
        rcases hj with h | h
        · omega
        · exact hP j h
      · simp; omega
      · simp; omega
    · by_cases hi0 : i = 0
      · subst hi0
        refine ⟨[], R, typed_nil _, hR, by simp, ?_, ?_⟩
        · simp [I.x0] at hw ha; omega
        · simp [I.h0]
      · obtain ⟨B, hBlt, hBw, hBv⟩ := I.chain i (by omega) (by omega)
        have hBt : Typed (m-1) B := fun j hj => by have := hBlt j hj; omega
        obtain ⟨P, Q, hP, hQ, hPa, hQb, hv⟩ :=
          split0 I (m-1) (by omega) B hBt a (X i - 1 - a) (by omega)
        refine ⟨P, Q ++ R, typed_mono hP (by omega),
          typed_append (typed_mono hQ (by omega)) hR, hPa, ?_, ?_⟩
        · simp at hw ⊢; omega
        · simp; omega

/-- `d' = 2`: two units of slack need at most `max m 2` refinements. -/
theorem split2 (I : Items X H n) : ∀ m, m ≤ n → ∀ N, Typed m N → ∀ a b,
    wt X N ≤ a + b + 2 → Split X H m N a b (max m 2) := by
  intro m hmn N
  induction N with
  | nil =>
    intro _ a b _
    exact ⟨[], [], typed_nil _, typed_nil _, by simp, by simp, by simp⟩
  | cons i R ih =>
    intro hN a b hw
    obtain ⟨hi, hR⟩ := typed_cons hN
    by_cases hb : wt X (i :: R) ≤ b
    · exact ⟨[], i :: R, typed_nil _, hN, by simp, hb, by simp⟩
    by_cases ha : X i ≤ a
    · obtain ⟨P, Q, hP, hQ, hPa, hQb, hv⟩ := ih hR (a - X i) b (by simp at hw; omega)
      refine ⟨i :: P, Q, ?_, hQ, ?_, hQb, ?_⟩
      · intro j hj
        simp at hj
        rcases hj with h | h
        · omega
        · exact hP j h
      · simp; omega
      · simp; omega
    · -- the item `i` straddles `a`; first shed it (to `P` exactly, or by one unit)
      -- the rest `R` then has at most one unit too many for `b`
      have shedR : wt X R ≤ b + 1 → ∃ Q, Typed m Q ∧ wt X Q ≤ b ∧ val H R ≤ val H Q + 1 := by
        intro hRb
        by_cases hRb' : wt X R ≤ b
        · exact ⟨R, hR, hRb', by omega⟩
        cases R with
        | nil => simp at hRb'
        | cons j R' =>
          obtain ⟨hj, hR'⟩ := typed_cons hR
          by_cases hj0 : j = 0
          · subst hj0
            refine ⟨R', hR', ?_, ?_⟩
            · simp [I.x0] at hRb ⊢; omega
            · simp [I.h0]
          · obtain ⟨B, hBlt, hBw, hBv⟩ := I.chain j (by omega) (by omega)
            refine ⟨B ++ R', typed_append (fun l hl => by have := hBlt l hl; omega) hR', ?_, ?_⟩
            · simp at hRb ⊢; omega
            · simp; omega
      by_cases hi0 : i = 0
      · subst hi0
        have hx := I.x0
        obtain ⟨Q, hQ, hQb, hv⟩ := shedR (by simp at hw; omega)
        refine ⟨[], Q, typed_nil _, hQ, by simp, hQb, ?_⟩
        simp [I.h0]; omega
      obtain ⟨B, hBlt, hBw, hBv⟩ := I.chain i (by omega) (by omega)
      have hBt : Typed (m-1) B := fun j hj => by have := hBlt j hj; omega
      by_cases hx : X i = a + 1
      · -- `i` ends at `a+1`: its predecessor goes to `P` exactly
        obtain ⟨Q, hQ, hQb, hv⟩ := shedR (by simp at hw; omega)
        refine ⟨B, Q, typed_mono hBt (by omega), hQ, by omega, hQb, ?_⟩
        simp
        have : 2 ≤ max m 2 := Nat.le_max_right _ _
        omega
      · -- `i` covers `(a, a+2)`: refine it, the pieces have one unit of slack
        obtain ⟨P, Q, hP, hQ, hPa, hQb, hv⟩ :=
          split1 I (m-1) (by omega) B hBt a (X i - 2 - a) (by omega)
        refine ⟨P, Q ++ R, typed_mono hP (by omega),
          typed_append (typed_mono hQ (by omega)) hR, hPa, ?_, ?_⟩
        · simp at hw ⊢; omega
        · simp
          have : m ≤ max m 2 := Nat.le_max_left _ _
          omega

end P20.Walk
