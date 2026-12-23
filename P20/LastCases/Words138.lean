module

public import P20.LastCases.Fam138

@[expose] public section

/-!
# E138N Words138: the mix-first cover words of a three-support cell

`cov3 m` lists the eight minimal covers of a three-letter mask `m` in E102's order.  For any
set of realized supports covering `m`, some cover consists of realized words, and its one-letter
words are letters that no realized mixed support contains (`cover_ok`, by `decide`).
-/
namespace P20.E138
open P20 P20.NS P20.Chk202 P20.Builder202

def masks3 : List Nat := [7, 11, 19, 13, 21, 25, 14, 22, 26, 28]

def cov3 : Nat → List (List Nat)
  | 7 => [[7], [1, 6], [5, 2], [3, 4], [5, 3], [3, 6], [5, 6], [1, 4, 2]]
  | 11 => [[11], [1, 10], [9, 2], [3, 8], [9, 3], [3, 10], [9, 10], [1, 8, 2]]
  | 19 => [[19], [1, 18], [17, 2], [3, 16], [17, 3], [3, 18], [17, 18], [1, 16, 2]]
  | 13 => [[13], [1, 12], [9, 4], [5, 8], [5, 9], [5, 12], [9, 12], [1, 4, 8]]
  | 21 => [[21], [1, 20], [17, 4], [5, 16], [5, 17], [5, 20], [17, 20], [1, 4, 16]]
  | 25 => [[25], [1, 24], [17, 8], [9, 16], [9, 17], [9, 24], [17, 24], [1, 8, 16]]
  | 14 => [[14], [12, 2], [4, 10], [8, 6], [6, 10], [12, 6], [12, 10], [4, 8, 2]]
  | 22 => [[22], [20, 2], [4, 18], [16, 6], [6, 18], [20, 6], [20, 18], [4, 16, 2]]
  | 26 => [[26], [24, 2], [8, 18], [16, 10], [10, 18], [24, 10], [24, 18], [8, 16, 2]]
  | 28 => [[28], [4, 24], [20, 8], [12, 16], [12, 20], [12, 24], [20, 24], [4, 8, 16]]
  | _ => []

/-- `s` is a submask of `m` -/
def subB (s m : Nat) : Bool := (List.range 5).all (fun z => !hasBit s z || hasBit m z)

def subs (m : Nat) : List Nat := (List.range 32).filter (fun s => s != 0 && subB s m)

def realB (m : Nat) (bs : List Bool) (w : Nat) : Bool := ((subs m).zip bs).any (fun e => e.1 == w && e.2)

def unionB (m : Nat) (bs : List Bool) : Bool :=
  (List.range 5).all (fun z => !hasBit m z || ((subs m).zip bs).any (fun e => e.2 && hasBit e.1 z))

def goodB (m : Nat) (bs : List Bool) (cv : List Nat) : Bool :=
  cv.all (realB m bs) &&
  cv.all (fun w => !(Nat.beq (maskPop w) 1) ||
    ((subs m).zip bs).all (fun e => !(e.2 && Nat.ble 2 (maskPop e.1) && Nat.beq ((e.1 / w) % 2) 1)))

theorem cover_ok : ∀ m ∈ masks3, ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
    unionB m [b0, b1, b2, b3, b4, b5, b6] = true →
    (cov3 m).any (goodB m [b0, b1, b2, b3, b4, b5, b6]) = true := by decide

theorem subs_len : ∀ m ∈ masks3, (subs m).length = 7 := by decide

theorem hasBit_div : ∀ s, s < 32 → ∀ z, z < 5 → hasBit s z = Nat.beq ((s / bitOf z) % 2) 1 := by decide

theorem pop_pos : ∀ s, s < 32 → s ≠ 0 → 1 ≤ maskPop s := by decide

theorem pop_one : ∀ s, s < 32 → maskPop s = 1 → ∀ z, z < 5 → hasBit s z = true → s = bitOf z := by decide

theorem bitOf_inj : ∀ z, z < 5 → ∀ z', z' < 5 → bitOf z = bitOf z' → z = z' := by decide

theorem pop_bitOf : ∀ z, z < 5 → maskPop (bitOf z) = 1 := by decide

theorem hasBit_bitOf : ∀ z, z < 5 → ∀ z', z' < 5 → hasBit (bitOf z) z' = (z == z') := by decide

theorem cov3_lt : ∀ m ∈ masks3, ∀ cv ∈ cov3 m, ∀ w ∈ cv, w < 32 := by decide

theorem cov3_sub : ∀ m ∈ masks3, ∀ cv ∈ cov3 m, ∀ w ∈ cv, w ≠ 0 ∧ subB w m = true := by decide

theorem zip_map_self {α β : Type} (l : List α) (f : α → β) :
    l.zip (l.map f) = l.map (fun s => (s, f s)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem subB_iff {s m : Nat} : subB s m = true ↔ ∀ z, z < 5 → hasBit s z = true → hasBit m z = true := by
  unfold subB
  rw [List.all_eq_true]
  constructor
  · intro h z hz hs
    have := h z (List.mem_range.mpr hz)
    rw [hs] at this; simpa using this
  · intro h z hz
    have hz := List.mem_range.mp hz
    cases hs : hasBit s z
    · rfl
    · simp [h z hz hs]

theorem mem_subs {s m : Nat} (h32 : s < 32) (h0 : s ≠ 0) (hs : subB s m = true) : s ∈ subs m := by
  unfold subs
  rw [List.mem_filter]
  refine ⟨List.mem_range.mpr h32, ?_⟩
  simp [h0, hs]

section
variable {S : P20.NS} {a x i j k : Int}

/-- the support mask of a factorization -/
def suppMask (a x i j k : Int) (lst : List Int) : Nat :=
  (if atomOf a x i j k 0 ∈ lst then 1 else 0) + (if atomOf a x i j k 1 ∈ lst then 2 else 0) +
  (if atomOf a x i j k 2 ∈ lst then 4 else 0) + (if atomOf a x i j k 3 ∈ lst then 8 else 0) +
  (if atomOf a x i j k 4 ∈ lst then 16 else 0)

theorem hasBit_supp (lst : List Int) (z : Nat) (hz : z < 5) :
    hasBit (suppMask a x i j k lst) z = true ↔ atomOf a x i j k z ∈ lst := by
  have h := hasBit_sum (decide (atomOf a x i j k 0 ∈ lst)) (decide (atomOf a x i j k 1 ∈ lst))
    (decide (atomOf a x i j k 2 ∈ lst)) (decide (atomOf a x i j k 3 ∈ lst)) (decide (atomOf a x i j k 4 ∈ lst)) z hz
  simp only [decide_eq_true_eq] at h
  unfold suppMask
  rw [h]
  rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) with rfl | rfl | rfl | rfl | rfl <;> simp

theorem supp_lt (lst : List Int) : suppMask a x i j k lst < 32 := by
  unfold suppMask; split <;> split <;> split <;> split <;> split <;> omega

theorem uses_of_mem {v : Int} {lst : List Int} (hz : S.Z v lst) {t : Int} (ht : t ∈ lst) : S.Uses v t := by
  unfold P20.NS.Uses
  have hs : (lst.erase t).sum + t = lst.sum := by
    clear hz
    induction lst with
    | nil => cases ht
    | cons u rest ih =>
      by_cases e : u = t
      · subst e; simp [List.erase_cons_head]; omega
      · rw [List.erase_cons_tail (by simpa using e)]
        have ht' : t ∈ rest := by
          rcases List.mem_cons.mp ht with h | h
          · exact absurd h.symm e
          · exact h
        simp only [List.sum_cons]; have := ih ht'; omega
  have hm : S.mem (lst.erase t).sum := S.sumMem _ (fun u hu => hz.1 u (List.mem_of_mem_erase hu))
  rw [show v - t = (lst.erase t).sum by have := hz.2; omega]
  exact hm

theorem len7 {l : List Bool} (h : l.length = 7) : ∃ b0 b1 b2 b3 b4 b5 b6, l = [b0, b1, b2, b3, b4, b5, b6] :=
  match l, h with
  | [b0, b1, b2, b3, b4, b5, b6], _ => ⟨b0, b1, b2, b3, b4, b5, b6, rfl⟩

theorem supp_sub (fr : S.Frame a x i j k) {v : Int} {m : Nat}
    (hM : ∀ z, z < 5 → (hasBit m z = true ↔ S.Uses v (atomOf a x i j k z)))
    {lst : List Int} (hl : S.Z v lst) : subB (suppMask a x i j k lst) m = true := by
  rw [subB_iff]
  intro z hz hs
  exact (hM z hz).mpr (uses_of_mem hl ((hasBit_supp lst z hz).mp hs))

open Classical in
/-- **mix-first cover words** of a three-support value -/
theorem words3 (fr : S.Frame a x i j k) {v : Int} {m : Nat} (hm : m ∈ masks3)
    (hM : ∀ z, z < 5 → (hasBit m z = true ↔ S.Uses v (atomOf a x i j k z))) :
    ∃ cv ∈ cov3 m,
      (∀ w ∈ cv, w < 32 ∧ ∃ lst, S.Z v lst ∧ ∀ z, z < 5 → (hasBit w z = true ↔ atomOf a x i j k z ∈ lst)) ∧
      (∀ w ∈ cv, maskPop w = 1 → ∀ z, z < 5 → w = bitOf z → ∀ lst, S.Z v lst →
        atomOf a x i j k z ∈ lst → ∀ t ∈ lst, t = atomOf a x i j k z) := by
  let Rb : Nat → Bool := fun w => decide (∃ lst, S.Z v lst ∧ suppMask a x i j k lst = w)
  have hzip : (subs m).zip ((subs m).map Rb) = (subs m).map (fun s => (s, Rb s)) := zip_map_self _ _
  have inZ : ∀ lst, S.Z v lst → suppMask a x i j k lst ≠ 0 →
      (suppMask a x i j k lst, true) ∈ (subs m).zip ((subs m).map Rb) := by
    intro lst hl h0
    rw [hzip, List.mem_map]
    refine ⟨_, mem_subs (supp_lt lst) h0 (supp_sub fr hM hl), ?_⟩
    simp only [Prod.mk.injEq, true_and, Rb, decide_eq_true_eq]
    exact ⟨lst, hl, rfl⟩
  have zipR : ∀ e ∈ (subs m).zip ((subs m).map Rb), e.2 = Rb e.1 := by
    intro e he
    rw [hzip, List.mem_map] at he
    obtain ⟨s, _, rfl⟩ := he; rfl
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, hb⟩ := len7 (l := (subs m).map Rb) (by rw [List.length_map]; exact subs_len m hm)
  have hun : unionB m [b0, b1, b2, b3, b4, b5, b6] = true := by
    rw [← hb]
    unfold unionB
    rw [List.all_eq_true]
    intro z hz
    have hz := List.mem_range.mp hz
    cases hmz : hasBit m z
    · rfl
    · have u := (hM z hz).mp hmz
      obtain ⟨w0, hw0⟩ := S.factor u
      let lst := atomOf a x i j k z :: w0
      have hl : S.Z v lst := ⟨fun t ht => by
        rcases List.mem_cons.mp ht with rfl | ht
        · exact atomOf_atom fr z hz
        · exact hw0.1 t ht, by simp only [lst, List.sum_cons, hw0.2]; omega⟩
      have hbit : hasBit (suppMask a x i j k lst) z = true := (hasBit_supp lst z hz).mpr (by simp [lst])
      have h0 : suppMask a x i j k lst ≠ 0 := by
        intro e; rw [e] at hbit
        rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) with rfl | rfl | rfl | rfl | rfl <;> cases hbit
      simp only [Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true]
      exact ⟨(suppMask a x i j k lst, true), inZ lst hl h0, rfl, hbit⟩
  have hc := cover_ok m hm b0 b1 b2 b3 b4 b5 b6 hun
  rw [List.any_eq_true] at hc
  obtain ⟨cv, hcv, hg⟩ := hc
  rw [← hb] at hg
  unfold goodB at hg
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hg
  obtain ⟨hr, hs⟩ := hg
  refine ⟨cv, hcv, fun w hw => ⟨cov3_lt m hm cv hcv w hw, ?_⟩, ?_⟩
  · have := hr w hw
    unfold realB at this
    rw [List.any_eq_true] at this
    obtain ⟨e, he, h⟩ := this
    rw [Bool.and_eq_true, beq_iff_eq] at h
    have := zipR e he
    rw [h.2] at this
    have hR : Rb w = true := by rw [← h.1]; exact this.symm
    simp only [Rb, decide_eq_true_eq] at hR
    obtain ⟨lst, hl, hs⟩ := hR
    exact ⟨lst, hl, fun z hz => by rw [← hs]; exact hasBit_supp lst z hz⟩
  · intro w hw hp z hz hwz lst hl hzl t ht
    have hsw := hs w hw
    rw [show Nat.beq (maskPop w) 1 = true from beqT hp, Bool.not_true, Bool.false_or,
      List.all_eq_true] at hsw
    have hbit : hasBit (suppMask a x i j k lst) z = true := (hasBit_supp lst z hz).mpr hzl
    have h0 : suppMask a x i j k lst ≠ 0 := by
      intro e; rw [e] at hbit
      rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) with rfl | rfl | rfl | rfl | rfl <;> cases hbit
    have hc2 := hsw _ (inZ lst hl h0)
    simp only at hc2
    rw [hwz, ← hasBit_div _ (supp_lt lst) z hz, hbit] at hc2
    have hpop : maskPop (suppMask a x i j k lst) = 1 := by
      have := pop_pos _ (supp_lt lst) h0
      have h2 : ¬ 2 ≤ maskPop (suppMask a x i j k lst) := by
        intro h2; rw [Nat.ble_eq_true_of_le h2] at hc2; cases hc2
      omega
    have e1 := pop_one _ (supp_lt lst) hpop z hz hbit
    obtain ⟨z', hz', rfl⟩ := atomOf_surj fr (hl.1 t ht)
    have hb' := (hasBit_supp lst z' hz').mpr ht
    have e2 := pop_one _ (supp_lt lst) hpop z' hz' hb'
    rw [bitOf_inj z' hz' z hz (by rw [← e1, ← e2])]

end
end P20.E138
