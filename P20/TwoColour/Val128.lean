module

public import P20.TwoColour.Pair128

@[expose] public section

/-!
# E128 Val128: from real words of the rows to the hypotheses of `checkA_sound`

Everything here is about lists; the semigroup enters only through `RowSem` and the beta bounds.
-/
namespace P20.Chk

variable (atom : Nat → Int) (bas : V3)

/-- A real word of a raw row with positive coefficients `cs`. -/
def RowSem (x : Raw) (cs : List Int) : Prop :=
  cs.length = x.2.2.length ∧ (∀ c ∈ cs, 1 ≤ c) ∧ x.2.2.Nodup ∧ (∀ a ∈ x.2.2, a < 5) ∧
  (lay x.1).dot bas + atom x.2.1 = ((x.2.2.zip cs).map fun y => y.2 * atom y.1).sum ∧
  (x.2.2.length = 1 → ∀ c ∈ cs, 2 ≤ c)

def dRaw : Raw := (0, 0, [])

/-- Coefficient variables: `var8 n a` is the coefficient of `a` in the word of row `n`. -/
def valOf (rows : List Raw) (cs : Nat → List Int) : Nat → Int := fun v =>
  if v = 0 then 0 else max 1 ((cs ((v - 1) / 5)).getD ((rows.getD ((v - 1) / 5) dRaw).2.2.idxOf ((v - 1) % 5)) 1)

theorem valOf_var (rows : List Raw) (cs : Nat → List Int) (n a : Nat) (ha : a < 5) :
    valOf rows cs (var8 n a) = max 1 ((cs n).getD ((rows.getD n dRaw).2.2.idxOf a) 1) := by
  unfold valOf var8
  have h1 : (5 * n + a + 1 - 1) / 5 = n := by omega
  have h2 : (5 * n + a + 1 - 1) % 5 = a := by omega
  simp only [show 5 * n + a + 1 ≠ 0 by omega, if_false, h1, h2]

theorem sum_idx (f : Nat → Int) : ∀ (s : List Nat) (cs : List Int), s.Nodup → cs.length = s.length →
    (s.map fun a => cs.getD (s.idxOf a) 1 * f a).sum = ((s.zip cs).map fun y => y.2 * f y.1).sum
  | [], _, _, _ => by simp
  | b :: s, [], _, h => by simp at h
  | b :: s, c :: cs, nd, h => by
    simp only [List.nodup_cons] at nd
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := sum_idx f s cs nd.2 h
    simp only [List.map_cons, List.sum_cons, List.zip_cons_cons, List.idxOf_cons_self,
      List.getD_cons_zero]
    rw [← ih]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    have : a ≠ b := fun e => nd.1 (e ▸ ha)
    rw [List.idxOf_cons]
    have hb : (b == a) = false := by simp [Ne.symm this]
    simp [hb]

theorem mkWFrom_len : ∀ (k : Nat) (rows : List Raw), (mkWFrom k rows).length = rows.length
  | _, [] => rfl
  | k, _ :: r => by simp [mkWFrom, mkWFrom_len (k + 1) r]

theorem mkWFrom_get : ∀ (k : Nat) (rows : List Raw) (n : Nat), n < rows.length →
    (mkWFrom k rows).getD n dw8 = let x := rows.getD n dRaw
      ⟨lay x.1, x.2.1, x.2.2.map fun a => (a, var8 (k + n) a)⟩
  | _, [], _, h => by simp at h
  | k, x :: r, 0, _ => by simp [mkWFrom, dRaw]
  | k, x :: r, n + 1, h => by
    simp only [mkWFrom, List.getD_cons_succ]
    rw [mkWFrom_get (k + 1) r n (by simp at h; omega)]
    simp [show k + 1 + n = k + (n + 1) by omega]

theorem edgesFrom_mem (fu : List (List Nat)) (bs : List (Nat × Nat × Nat)) :
    ∀ (k : Nat) (rows : List Raw) (e : Edge), e ∈ edgesFrom fu bs k rows →
      ∃ n, n < rows.length ∧ e ∈ rowEdges fu bs (k + n) (rows.getD n dRaw)
  | _, [], _, h => by simp [edgesFrom] at h
  | k, x :: r, e, h => by
    simp only [edgesFrom, List.mem_append] at h
    rcases h with h|h
    · exact ⟨0, by simp, by simpa [dRaw] using h⟩
    · obtain ⟨n, hn, hm⟩ := edgesFrom_mem fu bs (k + 1) r e h
      exact ⟨n + 1, by simp; omega, by
        rw [show k + (n + 1) = k + 1 + n by omega]; simpa using hm⟩

theorem valOf_pos (rows : List Raw) (cs : Nat → List Int) (v : Nat) (hv : v ≠ 0) :
    valOf rows cs v ≥ 1 := by
  unfold valOf; simp only [hv, if_false]; omega

theorem getD_ge (cs : List Int) (h : ∀ c ∈ cs, 1 ≤ c) (t : Nat) : cs.getD t 1 ≥ 1 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : cs[t]? with
  | none => simp
  | some c => simp only [Option.getD_some]; exact h c (List.mem_of_getElem? e)

theorem getD_ge2 (cs : List Int) (h : ∀ c ∈ cs, 2 ≤ c) (t : Nat) (ht : t < cs.length) : cs.getD t 1 ≥ 2 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
  exact h _ (List.getElem_mem ht)

section Sound
variable (rows : List Raw) (cs : Nat → List Int)
  (hrow : ∀ n, n < rows.length → RowSem atom bas (rows.getD n dRaw) (cs n))

include hrow in
theorem valOf_word (n : Nat) (hn : n < rows.length) (a : Nat) (ha : a ∈ (rows.getD n dRaw).2.2) :
    valOf rows cs (var8 n a) = (cs n).getD ((rows.getD n dRaw).2.2.idxOf a) 1 := by
  have h := hrow n hn
  rw [valOf_var rows cs n a (h.2.2.2.1 a ha)]
  have := getD_ge (cs n) h.2.1 ((rows.getD n dRaw).2.2.idxOf a)
  omega

include hrow in
theorem wordOK_rows (i : Nat) (hi : i < (mkW8 rows).length) :
    wordOK8 atom (valOf rows cs) bas ((mkW8 rows).getD i dw8) := by
  unfold mkW8 at hi ⊢
  rw [mkWFrom_len] at hi
  rw [mkWFrom_get 0 rows i hi]
  have h := hrow i hi
  obtain ⟨hl, _, nd, _, he, _⟩ := h
  unfold wordOK8
  simp only [Nat.zero_add, List.map_map, Function.comp_def]
  rw [he, ← sum_idx atom _ (cs i) nd hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  rw [valOf_word atom bas rows cs hrow i hi a ha]

include hrow in
theorem lowEdge (n : Nat) (hn : n < rows.length) (a : Nat) (ha : a ∈ (rows.getD n dRaw).2.2) :
    edgeOK (valOf rows cs) ⟨0, var8 n a, if (rows.getD n dRaw).2.2.length == 1 then 2 else 1⟩ := by
  unfold edgeOK
  simp only
  have h0 : valOf rows cs 0 = 0 := by simp [valOf]
  rw [h0, valOf_word atom bas rows cs hrow n hn a ha]
  have h := hrow n hn
  have hi : (rows.getD n dRaw).2.2.idxOf a < (cs n).length := by
    rw [h.1]; exact List.idxOf_lt_length_of_mem ha
  split
  · rename_i e
    have := getD_ge2 (cs n) (h.2.2.2.2.2 (by simpa using e)) _ hi
    omega
  · have := getD_ge (cs n) h.2.1 ((rows.getD n dRaw).2.2.idxOf a); omega


theorem rowEdges_mem (fu : List (List Nat)) (bs : List (Nat × Nat × Nat)) (n : Nat) (x : Raw) (e : Edge)
    (h : e ∈ rowEdges fu bs n x) : ∃ a ∈ x.2.2,
      e = ⟨0, var8 n a, if x.2.2.length == 1 then 2 else 1⟩ ∨
      ∃ b ∈ bs, b.1 = a ∧ (fu.getD (5 * x.1 + x.2.1) []).length = 2 ∧
        e = ⟨var8 n a, var8 b.2.1 a, if (fu.getD (5 * x.1 + x.2.1) []).contains b.2.2 then 0 else 1⟩ := by
  unfold rowEdges at h
  simp only [List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_filter, Bool.and_eq_true,
    beq_iff_eq] at h
  obtain ⟨a, ha, h⟩ := h
  rcases h with rfl | ⟨b, ⟨hb, rfl, hl⟩, rfl⟩
  · exact ⟨a, ha, .inl (by simp)⟩
  · exact ⟨b.1, ha, .inr ⟨b, hb, rfl, hl, rfl⟩⟩

variable (fu : List (List Nat)) (perm : List Nat)
  (hbeta : ∀ n, n < rows.length → ∀ a ∈ (rows.getD n dRaw).2.2, ∀ b ∈ betas rows perm, b.1 = a →
    (fu.getD (5 * (rows.getD n dRaw).1 + (rows.getD n dRaw).2.1) []).length = 2 →
    valOf rows cs (var8 b.2.1 a) ≥ valOf rows cs (var8 n a) +
      (if (fu.getD (5 * (rows.getD n dRaw).1 + (rows.getD n dRaw).2.1) []).contains b.2.2 then 0 else 1))

include hrow hbeta in
theorem initE_ok : ∀ e ∈ initE rows fu perm, edgeOK (valOf rows cs) e := by
  intro e he
  unfold initE at he
  obtain ⟨n, hn, hm⟩ := edgesFrom_mem fu _ 0 rows e he
  rw [Nat.zero_add] at hm
  obtain ⟨a, ha, h | ⟨b, hb, hba, hl, rfl⟩⟩ := rowEdges_mem fu _ n _ e hm
  · subst h; exact lowEdge atom bas rows cs hrow n hn a ha
  · unfold edgeOK; simp only
    have := hbeta n hn a ha b hb hba hl
    omega

theorem byAxis_ok (val : Nat → Int) (es : List Edge) (h : ∀ e ∈ es, edgeOK val e) :
    AllOK val (byAxis es) := by
  intro l hl e he
  simp only [byAxis, List.mem_map, List.mem_cons, List.mem_nil_iff, or_false] at hl
  obtain ⟨a, _, rfl⟩ := hl
  exact h e (List.mem_filter.mp he).1

include hrow hbeta in
/-- **Soundness of one pair certificate**, given real rows and the semigroup facts. -/
theorem pairCore_sound (M : Int → Prop) (h0 : M 0) (hadd : ∀ a b, M a → M b → M (a + b))
    (hT : ∀ t ∈ T89, ¬ M (t.dot bas))
    (hforb : ∀ x ∈ forb89 fu, ¬ M (x.1.dot bas + atom x.2.1 - atom x.2.2))
    (hat : ∀ c, c < 5 → M (atom c)) (ch : List Step)
    (ok : pairCore rows fu perm ch = true) : False := by
  unfold pairCore at ok
  have hw : ∀ i, i < (mkW8 rows).length → wordOK8 atom (valOf rows cs) bas ((mkW8 rows).getD i dw8) :=
    wordOK_rows atom bas rows cs hrow
  exact checkA_sound atom (valOf rows cs) bas (mkW8 rows) T89 (forb89 fu) M h0 hadd hT hforb hat hw
    (by simp [valOf]) (valOf_pos rows cs) (mkTree ch) _
    (byAxis_ok _ _ (initE_ok atom bas rows cs hrow fu perm hbeta)) ok

end Sound
end P20.Chk
