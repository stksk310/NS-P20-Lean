module

public import P20.TwoColour.Lists128
public import P20.TwoColour.Beta128

@[expose] public section

/-!
# E128 Bridge128: two single-column colours satisfy every hypothesis of a pair certificate

`Colour128` collects what E123A's `e88` gives for one colour (after its renaming): the cell, the
selection of minimal word families of its support table, and a real word for every selected
word (the pure row with coefficient at least two).  `pairFalse` shows that a passing pair
certificate is then contradictory.
-/
namespace P20.Chk
open P20 P20.NS

structure Colour128 (S : NS) (a x i j k p : Int) (sel : List (List (List Nat))) : Prop where
  C : Cell88 S a x i j k p
  hs : ∃ s0, s0 ∈ selsOf (tabOf S a x i j k p (S.F - p)) ∧ ∀ r w, w ∈ sel.getD r [] ↔ w ∈ s0.getD r []
  h0 : sel.getD 0 [] = [[1]]
  real : ∀ r sw, sw ∈ sel.getD r [] → ∃ cs, RowWord (atomF a x i j k) p (S.F - p) r sw cs ∧
    (r = 0 → ∀ c ∈ cs, 2 ≤ c)

variable {S : NS} {a x i j k p : Int} {sel : List (List (List Nat))}

theorem map_getD {α β : Type} (f : α → β) (l : List α) (r : Nat) (d : α) (e : β) (hr : r < l.length) :
    (l.map f).getD r e = f (l.getD r d) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hr]
  rfl

/-- The cells of a colour: duplicate-free words, whose letters are exactly the used atoms. -/
theorem cellFacts (K : Colour128 S a x i j k p sel) (r : Nat) (hr : r < 10) :
    (∀ w ∈ sel.getD r [], w.Nodup ∧ ∀ c ∈ w, c < 5) ∧
    ∀ c, c < 5 → (c ∈ (sel.getD r []).flatten ↔
      S.Uses (sideVal p (S.F - p) (decide (5 ≤ r)) + atomF a x i j k (r % 5)) (atomF a x i j k c)) := by
  have hl : (tabOf S a x i j k p (S.F - p)).length = 10 := by simp [tabOf]
  obtain ⟨s0, hs0, hiff⟩ := K.hs
  obtain ⟨_, hg⟩ := prod_get _ s0 hs0
  have hm := hg r (by simp [hl, hr])
  rw [map_getD _ _ r [] [] (by rw [hl]; exact hr), tabOf_get S p (S.F - p) r hr] at hm
  have RA := U5_mem S (a := a) (x := x) (i := i) (j := j) (k := k) (rv p (S.F - p) a x i j k r)
  obtain ⟨h1, h2⟩ := optFacts _ RA _ hm
  obtain ⟨_, sf⟩ := suppFacts _ RA
  refine ⟨fun w hw => ⟨(h1 w ((hiff r w).mp hw)).1, fun c hc => ((sf c).mp ((h1 w ((hiff r w).mp hw)).2 c hc)).1⟩,
    fun c hc => ?_⟩
  have hfl : c ∈ (sel.getD r []).flatten ↔ c ∈ (s0.getD r []).flatten := by
    simp only [List.mem_flatten]
    exact ⟨fun ⟨w, hw, hc⟩ => ⟨w, (hiff r w).mp hw, hc⟩, fun ⟨w, hw, hc⟩ => ⟨w, (hiff r w).mpr hw, hc⟩⟩
  rw [hfl]
  rw [h2 c, sf c, ← bget_U5 S _ c hc]
  unfold rv
  simp [hc]

/-- Real rows of one colour, renamed into the atoms `atom1` of the first colour. -/
theorem colourSem (K : Colour128 S a x i j k p sel) (perm : List Nat) (hp : perm = idP ∨ perm ∈ P96)
    (atom1 : Nat → Int) (hA : ∀ c, c < 5 → atomF a x i j k c = atom1 (perm.getD c 0)) (bas : V3) (l0 : Nat)
    (hl0 : (lay l0).dot bas = p) (hl1 : (lay (l0 + 1)).dot bas = S.F - p)
    (y : Raw) (hy : y ∈ colourRows sel perm l0) : ∃ cs, RowSem atom1 bas y cs := by
  obtain ⟨pf1, pf2, pf3⟩ := permFacts perm hp
  obtain ⟨t, h, ht, hh, w, hw, rfl⟩ := colourRows_mem sel perm l0 y hy
  have hix := pf2 h hh
  have hr : 5 * t + idxOf perm h < 10 := by unfold idxOf; omega
  obtain ⟨cf1, _⟩ := cellFacts K _ hr
  obtain ⟨nd, l5⟩ := cf1 w hw
  obtain ⟨cs, ⟨hlen, hpos, heq⟩, h0⟩ := K.real _ w hw
  have hmod : (5 * t + idxOf perm h) % 5 = idxOf perm h := by unfold idxOf; omega
  have hside : (lay (l0 + t)).dot bas = sideVal p (S.F - p) (decide (5 ≤ 5 * t + idxOf perm h)) := by
    rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl
    · simp only [Nat.add_zero, hl0, sideVal]; rw [if_neg (by unfold idxOf; simp; omega)]
    · rw [hl1, sideVal, if_pos (by simp)]
  have hatom : atomF a x i j k (idxOf perm h) = atom1 h := by
    unfold idxOf; rw [hA _ hix.1, hix.2]
  refine ⟨cs, by simpa using hlen, hpos, ?_, ?_, ?_, ?_⟩
  · simp only
    unfold List.Nodup at nd ⊢
    rw [List.pairwise_map]
    exact nd.imp_of_mem fun {c d} hc hd ne e => ne (pf3 c d (l5 c hc) (l5 d hd) e)
  · simp only [List.mem_map]
    rintro _ ⟨c, hc, rfl⟩
    exact pf1 c (l5 c hc)
  · simp only
    have heq' := heq
    rw [hmod] at heq'
    rw [hside, ← hatom, heq', List.zip_map_left, List.map_map]
    congr 1
    apply List.map_congr_left
    intro y hy
    simp only [Function.comp_def, Prod.map, id]
    rw [hA _ (l5 y.1 (List.of_mem_zip hy).1)]
  · intro h1
    simp only [List.length_map] at h1
    by_cases r0 : 5 * t + idxOf perm h = 0
    · exact h0 r0
    · intro c hc
      have hc1 := hpos c hc
      refine Classical.byContradiction fun hlt => ?_
      have c1 : c = 1 := by omega
      obtain ⟨b, rfl⟩ : ∃ b, w = [b] := by
        match w, h1 with
        | [b], _ => exact ⟨b, rfl⟩
      obtain ⟨c', rfl⟩ : ∃ c', cs = [c'] := by
        match cs, hlen with
        | [c'], _ => exact ⟨c', rfl⟩
      simp at hc; subst hc; subst c1
      simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Int.one_mul, Int.add_zero] at heq
      have hb5 := l5 b (by simp)
      have hv : S.P (sideVal p (S.F - p) (decide (5 ≤ 5 * t + idxOf perm h))) := by
        unfold sideVal; split
        · exact cell_q K.C
        · exact K.C.hp
      apply K.C.no (atomF a x i j k b) (atomF a x i j k ((5 * t + idxOf perm h) % 5))
        (atomF_atom S K.C.fr b hb5) (atomF_atom S K.C.fr _ (Nat.mod_lt _ (by omega)))
      rw [show atomF a x i j k b - atomF a x i j k ((5 * t + idxOf perm h) % 5) =
        sideVal p (S.F - p) (decide (5 ≤ 5 * t + idxOf perm h)) by omega]
      exact hv


/-- Full supports of one colour, in the atoms of the first colour. -/
theorem colourFull (K : Colour128 S a x i j k p sel) (perm : List Nat) (hp : perm = idP ∨ perm ∈ P96)
    (atom1 : Nat → Int) (hA : ∀ c, c < 5 → atomF a x i j k c = atom1 (perm.getD c 0))
    (t h b : Nat) (ht : t < 2) (hh : h < 5) (hb : b < 5) :
    b ∈ (fullCells sel perm).getD (5 * t + h) [] ↔
      S.Uses (sideVal p (S.F - p) (t == 1) + atom1 h) (atom1 b) := by
  obtain ⟨pf1, pf2, pf3⟩ := permFacts perm hp
  have hix := pf2 h hh
  have hbx := pf2 b hb
  have hr : 5 * t + idxOf perm h < 10 := by unfold idxOf; omega
  obtain ⟨cf1, cf2⟩ := cellFacts K _ hr
  rw [fullCells_get sel perm t h ht hh, mem_dedupN, List.mem_map]
  have hmod : (5 * t + idxOf perm h) % 5 = idxOf perm h := by unfold idxOf; omega
  have hside : sideVal p (S.F - p) (decide (5 ≤ 5 * t + idxOf perm h)) = sideVal p (S.F - p) (t == 1) := by
    rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl
    · simp only [sideVal]; rw [if_neg (by unfold idxOf; simp; omega), if_neg (by decide)]
    · simp [sideVal]
  have hatom : atomF a x i j k (idxOf perm h) = atom1 h := by
    unfold idxOf; rw [hA _ hix.1, hix.2]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have c5 : c < 5 := by
      obtain ⟨w, hw, hcw⟩ := List.mem_flatten.mp hc
      exact (cf1 w hw).2 c hcw
    have := (cf2 c c5).mp hc
    rw [hmod, hside, hatom, hA c c5] at this
    exact this
  · intro u
    refine ⟨perm.idxOf b, (cf2 _ hbx.1).mpr ?_, hbx.2⟩
    rw [hmod, hside, hatom, hA _ hbx.1, hbx.2]
    exact u

/-- A nonnegative combination of atoms splits off any one of its letters. -/
theorem sumSplit (M : Int → Prop) (h0 : M 0) (hadd : ∀ u v, M u → M v → M (u + v))
    (f : Nat → Int) (hf : ∀ c, c < 5 → M (f c)) :
    ∀ (s : List Nat) (cs : List Int), s.Nodup → (∀ c ∈ s, c < 5) → cs.length = s.length →
      (∀ c ∈ cs, 1 ≤ c) → ∀ a ∈ s, ∃ rest, M rest ∧
        ((s.zip cs).map fun y => y.2 * f y.1).sum = cs.getD (s.idxOf a) 1 * f a + rest
  | [], _, _, _, _, _, a, ha => by simp at ha
  | b :: s, [], _, _, h, _, _, _ => by simp at h
  | b :: s, c :: cs, nd, l5, hl, hpos, a, ha => by
    simp only [List.nodup_cons] at nd
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have tailM : ∀ (s : List Nat) (cs : List Int), (∀ c ∈ s, c < 5) → (∀ c ∈ cs, 1 ≤ c) →
        M ((s.zip cs).map fun y => y.2 * f y.1).sum := by
      intro s
      induction s with
      | nil => intro cs _ _; simpa using h0
      | cons d s ih =>
        intro cs l5' hp'
        cases cs with
        | nil => simpa using h0
        | cons e cs =>
          simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
          exact hadd _ _ (intMem M h0 hadd (hf d (l5' d (by simp))) (by have := hp' e (by simp); omega))
            (ih cs (fun c hc => l5' c (by simp [hc])) (fun c hc => hp' c (by simp [hc])))
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    by_cases e : a = b
    · subst e
      refine ⟨_, tailM s cs (fun c hc => l5 c (by simp [hc])) (fun c hc => hpos c (by simp [hc])), ?_⟩
      simp
    · have ha' : a ∈ s := by simpa [e] using ha
      obtain ⟨rest, hr, eq⟩ := sumSplit M h0 hadd f hf s cs nd.2 (fun c hc => l5 c (by simp [hc])) hl
        (fun c hc => hpos c (by simp [hc])) a ha'
      refine ⟨c * f b + rest, hadd _ _ (intMem M h0 hadd (hf b (l5 b (by simp))) (by have := hpos c (by simp); omega)) hr, ?_⟩
      rw [eq, List.idxOf_cons]
      have : (b == a) = false := by simp [Ne.symm e]
      simp only [this, Bool.false_eq_true, if_false, List.getD_cons_succ]
      omega


theorem sel0 (K : Colour128 S a x i j k p sel) : sel.getD 0 [] = [[1]] := K.h0

theorem idx_first (perm : List Nat) (hp : perm = idP ∨ perm ∈ P96) : idxOf perm (perm.getD 0 0) = 0 := by
  obtain ⟨pf1, pf2, pf3⟩ := permFacts perm hp
  have h := pf2 _ (pf1 0 (by omega))
  exact pf3 _ _ h.1 (by omega) h.2

theorem idP_get (c : Nat) (hc : c < 5) : idP.getD c 0 = c := by
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;> rfl

/-- The pure row of a colour sits at the first row of its cell. -/
theorem pureRow (rows : List Raw) (L0 a0 ax : Nat) (hex : (L0, a0, [ax]) ∈ rows)
    (hall : ∀ y ∈ rows, y.1 = L0 → y.2.1 = a0 → y.2.2 = [ax]) :
    rows.findIdx (fun y => y.1 == L0 && y.2.1 == a0) < rows.length ∧
      rows.getD (rows.findIdx (fun y => y.1 == L0 && y.2.1 == a0)) dRaw = (L0, a0, [ax]) := by
  have hlt : rows.findIdx (fun y => y.1 == L0 && y.2.1 == a0) < rows.length :=
    List.findIdx_lt_length_of_exists ⟨_, hex, by simp⟩
  refine ⟨hlt, ?_⟩
  have hp := List.findIdx_getElem (w := hlt)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  simp only [Option.getD_some]
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  have := hall _ (List.getElem_mem hlt) hp.1 hp.2
  generalize rows[rows.findIdx (fun y => y.1 == L0 && y.2.1 == a0)] = y at hp this ⊢
  obtain ⟨y1, y2, y3⟩ := y
  simp only at hp this
  rw [hp.1, hp.2, this]


section Pair
variable {a2 x2 i2 j2 k2 r : Int} {sel1 sel2 : List (List (List Nat))}
  (K1 : Colour128 S a x i j k p sel1) (K2 : Colour128 S a2 x2 i2 j2 k2 r sel2)
  (perm : List Nat) (hp : perm ∈ P96)
  (hA : ∀ c, c < 5 → atomF a2 x2 i2 j2 k2 c = atomF a x i j k (perm.getD c 0))

def bas128 (S : NS) (p r : Int) : V3 := ⟨S.F, p, r⟩

theorem lay_dot (l : Nat) (hl : l < 4) : (lay l).dot (bas128 S p r) =
    if l = 0 then p else if l = 1 then S.F - p else if l = 2 then r else S.F - r := by
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl|rfl|rfl|rfl <;>
    simp [lay, V3.dot, bas128] <;> omega

include K1 K2 hp hA in
theorem rowsSem : ∀ n, n < (rows89 sel1 sel2 perm).length →
    ∃ cs, RowSem (atomF a x i j k) (bas128 S p r) ((rows89 sel1 sel2 perm).getD n dRaw) cs := by
  intro n hn
  have m := getD_mem dRaw _ n hn
  unfold rows89 at m
  rcases List.mem_append.mp m with m|m
  · exact colourSem K1 idP (.inl rfl) (atomF a x i j k) (fun c hc => by rw [idP_get c hc]) _ 0
      (by rw [lay_dot 0 (by omega)]; simp) (by rw [lay_dot 1 (by omega)]; simp) _ m
  · exact colourSem K2 perm (.inr hp) (atomF a x i j k) hA _ 2
      (by rw [lay_dot 2 (by omega)]; simp) (by rw [lay_dot 3 (by omega)]; simp) _ m

theorem rowsShape : ∀ y ∈ rows89 sel1 sel2 perm, y.1 < 4 ∧ y.2.1 < 5 ∧
    ∃ t, t < 2 ∧ ∃ w ∈ (if y.1 < 2 then sel1 else sel2).getD (5 * t + idxOf (if y.1 < 2 then idP else perm) y.2.1) [],
      y.1 = (if y.1 < 2 then 0 else 2) + t ∧ y.2.2 = w.map ((if y.1 < 2 then idP else perm).getD · 0) := by
  intro y m
  unfold rows89 at m
  rcases List.mem_append.mp m with m|m
  · obtain ⟨t, h, ht, hh, w, hw, rfl⟩ := colourRows_mem _ _ _ _ m
    have : 0 + t < 2 := by omega
    simp only [this, if_true]
    exact ⟨by omega, hh, t, ht, w, hw, by omega, rfl⟩
  · obtain ⟨t, h, ht, hh, w, hw, rfl⟩ := colourRows_mem _ _ _ _ m
    have : ¬ (2 + t < 2) := by omega
    simp only [this, if_false]
    exact ⟨by omega, hh, t, ht, w, hw, by omega, rfl⟩

include K1 K2 hp hA in
/-- Membership in the full supports of the pair. -/
theorem fuMem (L h b : Nat) (hL : L < 4) (hh : h < 5) (hb : b < 5) :
    b ∈ (fulls89 sel1 sel2 perm).getD (5 * L + h) [] ↔
      S.Uses ((lay L).dot (bas128 S p r) + atomF a x i j k h) (atomF a x i j k b) := by
  unfold fulls89
  rw [lay_dot L hL]
  rw [List.getD_eq_getElem?_getD]
  by_cases h2 : L < 2
  · rw [List.getElem?_append_left (by rw [fullCells_len]; omega), ← List.getD_eq_getElem?_getD]
    rw [colourFull K1 idP (.inl rfl) (atomF a x i j k) (fun c hc => by rw [idP_get c hc]) L h b h2 hh hb]
    rcases (show L = 0 ∨ L = 1 by omega) with rfl|rfl <;> simp [sideVal]
  · rw [List.getElem?_append_right (by rw [fullCells_len]; omega), fullCells_len,
      show 5 * L + h - 10 = 5 * (L - 2) + h by omega, ← List.getD_eq_getElem?_getD]
    rw [colourFull K2 perm (.inr hp) (atomF a x i j k) hA (L - 2) h b (by omega) hh hb]
    rcases (show L = 2 ∨ L = 3 by omega) with rfl|rfl <;> simp [sideVal]


include K1 K2 hp in
theorem fuShape (L h : Nat) (hL : L < 4) (hh : h < 5) :
    ((fulls89 sel1 sel2 perm).getD (5 * L + h) []).Nodup ∧
      ∀ d ∈ (fulls89 sel1 sel2 perm).getD (5 * L + h) [], d < 5 := by
  unfold fulls89
  rw [List.getD_eq_getElem?_getD]
  have gen : ∀ (sel : List (List (List Nat))) (pm : List Nat) (a x i j k q : Int),
      Colour128 S a x i j k q sel → (pm = idP ∨ pm ∈ P96) → ∀ t, t < 2 →
      ((fullCells sel pm).getD (5 * t + h) []).Nodup ∧ ∀ d ∈ (fullCells sel pm).getD (5 * t + h) [], d < 5 := by
    intro sel pm a x i j k q K hpm t ht
    obtain ⟨pf1, pf2, _⟩ := permFacts pm hpm
    rw [fullCells_get sel pm t h ht hh]
    refine ⟨nodup_dedupN _, fun d hd => ?_⟩
    rw [mem_dedupN, List.mem_map] at hd
    obtain ⟨c, hc, rfl⟩ := hd
    obtain ⟨w, hw, hcw⟩ := List.mem_flatten.mp hc
    have hr : 5 * t + idxOf pm h < 10 := by have := (pf2 h hh).1; unfold idxOf; omega
    exact pf1 c (((cellFacts K _ hr).1 w hw).2 c hcw)
  by_cases h2 : L < 2
  · rw [List.getElem?_append_left (by rw [fullCells_len]; omega), ← List.getD_eq_getElem?_getD]
    exact gen sel1 idP a x i j k p K1 (.inl rfl) L h2
  · rw [List.getElem?_append_right (by rw [fullCells_len]; omega), fullCells_len,
      show 5 * L + h - 10 = 5 * (L - 2) + h by omega, ← List.getD_eq_getElem?_getD]
    exact gen sel2 perm a2 x2 i2 j2 k2 r K2 (.inr hp) (L - 2) (by omega)

theorem pair_of_len2 (F : List Nat) (nd : F.Nodup) (hl : F.length = 2) (a : Nat) (ha : a ∈ F) :
    ∃ z, z ≠ a ∧ z ∈ F ∧ ∀ d, d ∈ F ↔ d = a ∨ d = z := by
  match F, hl with
  | [u, v], _ =>
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or] at nd ha
    rcases ha with rfl|rfl
    · exact ⟨v, Ne.symm nd.1, by simp, fun d => by simp⟩
    · exact ⟨u, nd.1, by simp, fun d => by simp; omega⟩

include K1 K2 hp in
/-- The two pure rows of the pair. -/
theorem pureRows :
    ((0, 0, [1]) ∈ rows89 sel1 sel2 perm ∧ ∀ y ∈ rows89 sel1 sel2 perm, y.1 = 0 → y.2.1 = 0 → y.2.2 = [1]) ∧
    ((2, perm.getD 0 0, [perm.getD 1 0]) ∈ rows89 sel1 sel2 perm ∧
      ∀ y ∈ rows89 sel1 sel2 perm, y.1 = 2 → y.2.1 = perm.getD 0 0 → y.2.2 = [perm.getD 1 0]) := by
  obtain ⟨pf1, _, _⟩ := permFacts perm (.inr hp)
  have i0 := idx_first perm (.inr hp)
  have s1 := sel0 K1
  have s2 := sel0 K2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold rows89 colourRows
    apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨0, by simp, ?_⟩
    rw [show idxOf idP 0 = 0 from rfl, s1]
    simp only [cellRows, List.map_cons, List.map_nil, List.mem_singleton]
    rfl
  · intro y hy e1 e2
    obtain ⟨_, _, t, ht, w, hw, ey, ew⟩ := rowsShape perm y hy
    rw [e1] at hw ey ew; rw [e2] at hw
    simp only [show (0 : Nat) < 2 by omega, if_true] at hw ey ew
    have t0 : t = 0 := by omega
    subst t0
    have : idxOf idP 0 = 0 := rfl
    rw [Nat.mul_zero, Nat.zero_add, this, s1] at hw
    simp at hw; subst hw; rw [ew]; rfl
  · unfold rows89 colourRows
    apply List.mem_append_right; apply List.mem_append_left
    apply List.mem_flatMap.mpr
    have h0 := pf1 0 (by omega)
    refine ⟨perm.getD 0 0, by simp only [List.mem_cons, List.mem_nil_iff, or_false]; omega, ?_⟩
    rw [i0, s2]
    simp only [cellRows, List.map_cons, List.map_nil, List.mem_singleton]
  · intro y hy e1 e2
    obtain ⟨_, _, t, ht, w, hw, ey, ew⟩ := rowsShape perm y hy
    rw [e1] at hw ey ew; rw [e2] at hw
    simp only [show ¬ ((2 : Nat) < 2) by omega, if_false] at hw ey ew
    have t0 : t = 0 := by omega
    subst t0
    rw [Nat.mul_zero, Nat.zero_add, i0, s2] at hw
    simp at hw; subst hw; rw [ew]; rfl

include K1 K2 hp hA in
/-- **A passing pair certificate contradicts two single-column colours.** -/
theorem pairFalse (ch : List Step) (ok : pairOK sel1 sel2 perm ch = true) : False := by
  have fr := K1.C.fr
  have exS := rowsSem K1 K2 perm hp hA
  let cs : Nat → List Int := fun n => if h : n < (rows89 sel1 sel2 perm).length then Classical.choose (exS n h) else []
  have hrow : ∀ n, n < (rows89 sel1 sel2 perm).length → RowSem (atomF a x i j k) (bas128 S p r) ((rows89 sel1 sel2 perm).getD n dRaw) (cs n) := by
    intro n hn
    have := Classical.choose_spec (exS n hn)
    simp only [cs, dif_pos hn]
    exact this
  have hat : ∀ c, c < 5 → S.mem ((atomF a x i j k) c) := fun c hc => (atomF_atom S fr c hc).1
  have hq1 := cell_q K1.C
  have hq2 := cell_q K2.C
  -- targets
  have hT : ∀ t ∈ T89, ¬ S.mem (t.dot (bas128 S p r)) := by
    intro t ht
    simp only [T89, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl
    · rw [lay_dot 0 (by omega)]; simpa using K1.C.hp.1.1
    · rw [lay_dot 1 (by omega)]; simpa using hq1.1.1
    · rw [lay_dot 2 (by omega)]; simpa using K2.C.hp.1.1
    · rw [lay_dot 3 (by omega)]; simpa using hq2.1.1
    · simpa [V3.dot, bas128] using S.gap
  -- forbidden adjustments
  have hforb : ∀ y ∈ forb89 (fulls89 sel1 sel2 perm), ¬ S.mem (y.1.dot (bas128 S p r) + (atomF a x i j k) y.2.1 - (atomF a x i j k) y.2.2) := by
    intro y hy
    simp only [forb89, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_cons,
      List.mem_nil_iff, or_false, Bool.not_eq_true', List.contains_iff_mem] at hy
    obtain ⟨l, hl, h, hh, b, ⟨hb, nb⟩, rfl⟩ := hy
    have l4 : l < 4 := by omega
    have h5 : h < 5 := by omega
    have b5 : b < 5 := by omega
    intro m
    have := (fuMem K1 K2 perm hp hA l h b l4 h5 b5).mpr (by unfold Uses; simpa using m)
    have nb2 := nb
    exact absurd (List.elem_iff.mpr this) (by simpa using nb)
  have hcs0 : ∀ n, n < (rows89 sel1 sel2 perm).length → ∀ a' ∈ ((rows89 sel1 sel2 perm).getD n dRaw).2.2,
      valOf (rows89 sel1 sel2 perm) cs (var8 n a') = (cs n).getD (((rows89 sel1 sel2 perm).getD n dRaw).2.2.idxOf a') 1 :=
    fun n hn a' ha' => valOf_word (atomF a x i j k) (bas128 S p r) _ cs hrow n hn a' ha'
  -- the pure rows and their coefficients
  obtain ⟨⟨pe1, pa1⟩, ⟨pe2, pa2⟩⟩ := pureRows K1 K2 perm hp
  obtain ⟨pf1, pf2, pf3⟩ := permFacts perm (.inr hp)
  have pureβ : ∀ L0 a0 ax, L0 < 4 → (L0, a0, [ax]) ∈ rows89 sel1 sel2 perm →
      (∀ y ∈ rows89 sel1 sel2 perm, y.1 = L0 → y.2.1 = a0 → y.2.2 = [ax]) →
      let n0 := (rows89 sel1 sel2 perm).findIdx (fun y => y.1 == L0 && y.2.1 == a0)
      (lay L0).dot (bas128 S p r) + atomF a x i j k a0 =
        valOf (rows89 sel1 sel2 perm) cs (var8 n0 ax) * atomF a x i j k ax := by
    intro L0 a0 ax _ hex hall n0
    obtain ⟨hlt, hget⟩ := pureRow _ L0 a0 ax hex hall
    have hr := hrow n0 hlt
    rw [hcs0 n0 hlt ax (by rw [hget]; simp), hget]
    obtain ⟨hl, _, _, _, he, _⟩ := hr
    rw [hget] at hl he
    simp only at hl he
    match hcs : cs n0, hl with
    | [c0], _ =>
      rw [hcs] at he
      simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Int.add_zero] at he
      simp [he]
  have hbeta : ∀ n, n < (rows89 sel1 sel2 perm).length → ∀ a' ∈ ((rows89 sel1 sel2 perm).getD n dRaw).2.2,
      ∀ b ∈ betas (rows89 sel1 sel2 perm) perm, b.1 = a' →
      ((fulls89 sel1 sel2 perm).getD (5 * ((rows89 sel1 sel2 perm).getD n dRaw).1 +
        ((rows89 sel1 sel2 perm).getD n dRaw).2.1) []).length = 2 →
      valOf (rows89 sel1 sel2 perm) cs (var8 b.2.1 a') ≥ valOf (rows89 sel1 sel2 perm) cs (var8 n a') +
        (if ((fulls89 sel1 sel2 perm).getD (5 * ((rows89 sel1 sel2 perm).getD n dRaw).1 +
          ((rows89 sel1 sel2 perm).getD n dRaw).2.1) []).contains b.2.2 then 0 else 1) := by
    intro n hn a' ha' b hb hba hl2
    have ym := getD_mem dRaw _ n hn
    obtain ⟨L4, h5, _⟩ := rowsShape perm _ ym
    generalize hy : (rows89 sel1 sel2 perm).getD n dRaw = y at ha' hl2 ⊢ L4 h5
    obtain ⟨L, h, ls⟩ := y
    simp only at ha' hl2 L4 h5 ⊢
    have hr := hrow n hn
    rw [hy] at hr
    obtain ⟨hlen, hpos, nd, l5, he, _⟩ := hr
    simp only at hlen nd l5 he
    have hva := hcs0 n hn a' (by rw [hy]; exact ha')
    rw [hy] at hva
    simp only at hva
    rw [hva]
    obtain ⟨rest, hrest, hsplit⟩ := sumSplit S.mem S.zero (fun _ _ => S.add) (atomF a x i j k) hat
      ls (cs n) nd l5 hlen hpos a' ha'
    have a5 := l5 a' ha'
    have ca1 := getD_ge (cs n) hpos (ls.idxOf a')
    generalize hca : (cs n).getD (ls.idxOf a') 1 = ca at hsplit ca1 ⊢
    generalize hw : (lay L).dot (bas128 S p r) + atomF a x i j k h = w at he
    have hwe : w = ca * atomF a x i j k a' + rest := by rw [he, hsplit]
    obtain ⟨fnd, flt⟩ := fuShape K1 K2 perm hp L h L4 h5
    have fm := fun d (hd : d < 5) => fuMem K1 K2 perm hp hA L h d L4 h5 hd
    rw [hw] at fm
    have aIn : a' ∈ (fulls89 sel1 sel2 perm).getD (5 * L + h) [] := by
      apply (fm a' a5).mpr
      unfold Uses
      rw [show w - atomF a x i j k a' = (ca - 1) * atomF a x i j k a' + rest by
        rw [hwe]; simp only [Int.sub_mul, Int.one_mul]; omega]
      exact S.add (S.scaleMem (hat a' a5) (by omega)) hrest
    obtain ⟨z, hza, hzF, hziff⟩ := pair_of_len2 _ fnd hl2 a' aIn
    have z5 := flt z hzF
    have two : ∀ B, S.Atom B → S.Uses w B → B = atomF a x i j k a' ∨ B = atomF a x i j k z := by
      intro B hB uB
      obtain ⟨d, hd, rfl⟩ := atomF_cover S fr B hB
      rcases (hziff d).mp ((fm d hd).mpr uB) with rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
    have hzu : S.Uses w (atomF a x i j k z) := (fm z z5).mp hzF
    have hzx : atomF a x i j k z ≠ atomF a x i j k a' := fun e => hza (atomF_inj S fr z a' z5 a5 e)
    have hcont : ∀ d, d < 5 → ((((fulls89 sel1 sel2 perm).getD (5 * L + h) []).contains d) = true ↔
        S.Uses w (atomF a x i j k d)) := fun d hd => by rw [List.contains_iff_mem]; exact fm d hd
    simp only [betas, firstRow, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl|rfl
    · -- the first colour: axis x, input a
      simp only at hba ⊢
      subst hba
      have hβ := pureβ 0 0 1 (by omega) pe1 pa1
      simp only at hβ
      rw [lay_dot 0 (by omega)] at hβ
      simp only [if_true] at hβ
      obtain ⟨le, lt⟩ := betaLe128 K1.C _ (by simpa [atomF] using hβ) w ca rest
        (by simpa [atomF] using hwe) hrest _ (atomF_atom S fr z z5) (by simpa [atomF] using hzx)
        (by simpa [atomF] using two) hzu
      split
      · omega
      · rename_i hc
        have := lt (fun u => hc ((hcont 0 (by omega)).mpr (by simpa [atomF] using u)))
        omega
    · simp only at hba ⊢
      subst hba
      have hβ := pureβ 2 (perm.getD 0 0) (perm.getD 1 0) (by omega) pe2 pa2
      simp only at hβ
      rw [lay_dot 2 (by omega)] at hβ
      simp only [show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, if_false, if_true] at hβ
      have e0 := hA 0 (by omega)
      have e1 := hA 1 (by omega)
      simp only [atomF, List.getD_cons_zero, List.getD_cons_succ] at e0 e1
      obtain ⟨le, lt⟩ := betaLe128 K2.C _ (by rw [e0, e1]; exact hβ) w ca rest
        (by rw [e1]; exact hwe) hrest _ (atomF_atom S fr z z5) (by rw [e1]; exact hzx)
        (by rw [e1]; exact two) hzu
      split
      · omega
      · rename_i hc
        have := lt (fun u => hc ((hcont _ (pf1 0 (by omega))).mpr (by rw [e0] at u; exact u)))
        omega
  exact pairCore_sound (atomF a x i j k) (bas128 S p r) (rows89 sel1 sel2 perm) cs hrow
    (fulls89 sel1 sel2 perm) perm hbeta S.mem S.zero (fun _ _ => S.add) hT hforb hat ch ok

end Pair
end P20.Chk
