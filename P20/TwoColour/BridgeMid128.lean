module

public import P20.TwoColour.Bridge128
public import P20.TwoColour.MidDefs128

@[expose] public section

/-!
# E128 BridgeMid128: a non-midpoint single-cell colour and a midpoint single-cell colour

E89 midpoint pairs (E120 §3, `E89/checks/independent_mid.py`).  The midpoint colour `f = F/2` is
written twice, in layers 2 and 3 (with the basis `(F, p, f)` both layers have the value `f`).
Only the cells of the keep mask give rows; the full supports come from all five cells.
-/
namespace P20.Chk
open P20 P20.NS

theorem maskD_get (sel : List (List (List Nat))) (keep : List Bool) (t c : Nat) (ht : t < 2) (hc : c < 5) :
    (maskD sel keep).getD (5 * t + c) [] = if keep.getD c false then sel.getD c [] else [] := by
  rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl <;>
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem dbl_get (sel : List (List (List Nat))) (hl : sel.length = 5) (t c : Nat) (ht : t < 2) (hc : c < 5) :
    (sel ++ sel).getD (5 * t + c) [] = sel.getD c [] := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl
  · rw [List.getElem?_append_left (by omega)]; simp
  · rw [List.getElem?_append_right (by omega), hl]; congr 2; omega

/-! ## Soundness of `midCore` (as `pairCore_sound`, with an arbitrary list of pure columns) -/

section SoundM
variable (atom : Nat → Int) (bas : V3) (rows : List Raw) (cs : Nat → List Int)
  (hrow : ∀ n, n < rows.length → RowSem atom bas (rows.getD n dRaw) (cs n))
  (fu : List (List Nat)) (bs : List (Nat × Nat × Nat))
  (hbeta : ∀ n, n < rows.length → ∀ a ∈ (rows.getD n dRaw).2.2, ∀ b ∈ bs, b.1 = a →
    (fu.getD (5 * (rows.getD n dRaw).1 + (rows.getD n dRaw).2.1) []).length = 2 →
    valOf rows cs (var8 b.2.1 a) ≥ valOf rows cs (var8 n a) +
      (if (fu.getD (5 * (rows.getD n dRaw).1 + (rows.getD n dRaw).2.1) []).contains b.2.2 then 0 else 1))

include hrow hbeta in
theorem edges_ok : ∀ e ∈ edgesFrom fu bs 0 rows, edgeOK (valOf rows cs) e := by
  intro e he
  obtain ⟨n, hn, hm⟩ := edgesFrom_mem fu _ 0 rows e he
  rw [Nat.zero_add] at hm
  obtain ⟨a, ha, h | ⟨b, hb, hba, hl, rfl⟩⟩ := rowEdges_mem fu _ n _ e hm
  · subst h; exact lowEdge atom bas rows cs hrow n hn a ha
  · unfold edgeOK; simp only
    have := hbeta n hn a ha b hb hba hl
    omega

include hrow hbeta in
theorem coreG_sound (M : Int → Prop) (h0 : M 0) (hadd : ∀ a b, M a → M b → M (a + b))
    (hT : ∀ t ∈ T89, ¬ M (t.dot bas))
    (hforb : ∀ x ∈ forb89 fu, ¬ M (x.1.dot bas + atom x.2.1 - atom x.2.2))
    (hat : ∀ c, c < 5 → M (atom c)) (ch : List Step)
    (ok : checkA (mkW8 rows) T89 (forb89 fu) (byAxis (edgesFrom fu bs 0 rows)) (mkTree ch) = true) : False :=
  checkA_sound atom (valOf rows cs) bas (mkW8 rows) T89 (forb89 fu) M h0 hadd hT hforb hat
    (wordOK_rows atom bas rows cs hrow) (by simp [valOf]) (valOf_pos rows cs) (mkTree ch) _
    (byAxis_ok _ _ (edges_ok atom bas rows cs hrow fu bs hbeta)) ok
end SoundM

/-! ## The midpoint colour -/

variable {S : NS} {a x i j k p : Int}

/-- A midpoint single-cell colour `f` with frame `a x i j k`, a selection `sel` of its five rows
    (for the supports), and a keep mask on whose cells the words are real. -/
structure ColourMid128 (S : NS) (a x i j k f : Int) (sel : List (List (List Nat))) (keep : List Bool) (t : Nat) : Prop where
  C : MidCell S a x i j k f
  ht : t < 6
  tg : tab5 S a x i j k f = midTabs.getD t []
  hs : sel ∈ selsOf (tab5 S a x i j k f)
  h0 : sel.getD 0 [] = [[1]]
  k0 : keep.getD 0 false = true
  real : ∀ r sw, keep.getD r false = true → sw ∈ sel.getD r [] →
    ∃ cs, RowWord (atomF a x i j k) f f r sw cs ∧ (r = 0 → ∀ c ∈ cs, 2 ≤ c)

theorem betaLeM (C : MidCell S a x i j k p) (β : Int) (hβ : p + a = β * x) (w c rest : Int)
    (hw : w = c * x + rest) (hrest : S.mem rest) (z : Int) (hz : S.Atom z) (hzx : z ≠ x)
    (two : ∀ b, S.Atom b → S.Uses w b → b = x ∨ b = z) (hzu : S.Uses w z) :
    c ≤ β ∧ (¬ S.Uses w a → c < β) := by
  have fr := C.fr
  have hxa : x ≠ a := by
    have := fr.nd; simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff] at this; omega
  have hpx : S.mem (p + x) := C.hp.1.2 x fr.hx.1 fr.hx.2.1
  have le : c ≤ β := by
    refine Classical.byContradiction fun hlt => ?_
    have m0 : S.mem ((c - β - 1) * x) := S.scaleMem fr.hx.1 (by omega)
    have ew : w = (c - β - 1) * x + rest + a + (p + x) := by
      rw [hw]; simp only [Int.sub_mul, Int.one_mul] at *; omega
    have ua : S.Uses w a := by
      unfold Uses; rw [show w - a = (c - β - 1) * x + rest + (p + x) by omega]
      exact S.add (S.add m0 hrest) hpx
    have az : a = z := by
      rcases two a fr.ha ua with h|h
      · exact absurd h.symm hxa
      · exact h
    have single : S.Single (p + x) a := by
      intro b hb ub
      have uw : S.Uses w b := by
        unfold Uses at ub ⊢
        rw [show w - b = (c - β - 1) * x + rest + a + (p + x - b) by omega]
        exact S.add (S.add (S.add m0 hrest) fr.ha.1) ub
      rcases two b hb uw with h|h
      · subst h; unfold Uses at ub; rw [show p + b - b = p by omega] at ub; exact (C.hp.1.1 ub).elim
      · rw [h, ← az]
    exact hxa (C.onlyP x a ⟨C.hp, fr.hx, single⟩)
  refine ⟨le, fun nua => ?_⟩
  refine Classical.byContradiction fun hge => ?_
  have hcb : c = β := by omega
  subst hcb
  by_cases r0 : rest = 0
  · subst r0
    have : w = p + a := by rw [hw, hβ]; omega
    rw [this] at hzu
    exact hzx (C.cell.2.2 z hz hzu)
  · have rp : 0 < rest := by have := S.pos hrest; omega
    apply nua
    unfold Uses
    rw [show w - a = p + rest by rw [hw, ← hβ]; omega]
    exact C.hp.1.2 rest hrest rp

variable {sel : List (List (List Nat))} {keep : List Bool} {t : Nat}

theorem selLen5 (K : ColourMid128 S a x i j k p sel keep t) : sel.length = 5 := by
  have := (prod_get _ sel K.hs).1
  simpa [tab5] using this

theorem cellFactsM (K : ColourMid128 S a x i j k p sel keep t) (r : Nat) (hr : r < 5) :
    (∀ w ∈ sel.getD r [], w.Nodup ∧ ∀ c ∈ w, c < 5) ∧
    ∀ c, c < 5 → (c ∈ (sel.getD r []).flatten ↔
      S.Uses (p + atomF a x i j k r) (atomF a x i j k c)) := by
  have hl : (tab5 S a x i j k p).length = 5 := by simp [tab5]
  obtain ⟨_, hg⟩ := prod_get _ sel K.hs
  have hm := hg r (by simp [hl, hr])
  rw [map_getD _ _ r [] [] (by rw [hl]; exact hr), tab5_get S p r hr] at hm
  have RA := U5_mem S (a := a) (x := x) (i := i) (j := j) (k := k) (p + atomF a x i j k r)
  obtain ⟨h1, h2⟩ := optFacts _ RA _ hm
  obtain ⟨_, sf⟩ := suppFacts _ RA
  refine ⟨fun w hw => ⟨(h1 w hw).1, fun c hc => ((sf c).mp ((h1 w hw).2 c hc)).1⟩, fun c hc => ?_⟩
  rw [h2 c, sf c, ← bget_U5 S _ c hc]
  simp [hc]

theorem midQ (K : ColourMid128 S a x i j k p sel keep t) : S.F - p = p := by have := K.C.mid; omega

/-- Real rows of the midpoint colour (kept cells), renamed into the atoms `atom1`. -/
theorem colourSemM (K : ColourMid128 S a x i j k p sel keep t) (perm : List Nat) (hp : perm ∈ P96)
    (atom1 : Nat → Int) (hA : ∀ c, c < 5 → atomF a x i j k c = atom1 (perm.getD c 0)) (bas : V3)
    (hl0 : (lay 2).dot bas = p) (hl1 : (lay 3).dot bas = p)
    (y : Raw) (hy : y ∈ colourRows (maskD sel keep) perm 2) : ∃ cs, RowSem atom1 bas y cs := by
  obtain ⟨pf1, pf2, pf3⟩ := permFacts perm (.inr hp)
  obtain ⟨t, h, ht, hh, w, hw, rfl⟩ := colourRows_mem _ perm 2 y hy
  have hix := pf2 h hh
  have hi5 : idxOf perm h < 5 := by unfold idxOf; exact hix.1
  rw [maskD_get sel keep t _ ht hi5] at hw
  split at hw
  case isFalse => simp at hw
  rename_i hk
  obtain ⟨cf1, _⟩ := cellFactsM K _ hi5
  obtain ⟨nd, l5⟩ := cf1 w hw
  obtain ⟨cs, ⟨hlen, hpos, heq⟩, h0⟩ := K.real _ w hk hw
  have hmod : idxOf perm h % 5 = idxOf perm h := Nat.mod_eq_of_lt hi5
  have hside : (lay (2 + t)).dot bas = sideVal p p (decide (5 ≤ idxOf perm h)) := by
    have : sideVal p p (decide (5 ≤ idxOf perm h)) = p := by unfold sideVal; split <;> rfl
    rw [this]
    rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl
    · exact hl0
    · exact hl1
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
    by_cases r0 : idxOf perm h = 0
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
      have hv : sideVal p p (decide (5 ≤ idxOf perm h)) = p := by unfold sideVal; split <;> rfl
      apply K.C.no (atomF a x i j k b) (atomF a x i j k (idxOf perm h % 5))
        (atomF_atom S K.C.fr b hb5) (atomF_atom S K.C.fr _ (Nat.mod_lt _ (by omega)))
      rw [show atomF a x i j k b - atomF a x i j k (idxOf perm h % 5) =
        sideVal p p (decide (5 ≤ idxOf perm h)) by omega, hv]
      exact K.C.hp

theorem tabCells_get (t h c : Nat) (ht : t < 6) (hh : h < 2) (hc : c < 5) :
    (tabCells t).getD (5 * h + c) [] = [supp ((midTabs.getD t []).getD c [])] := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;>
  rcases (show h = 0 ∨ h = 1 by omega) with rfl|rfl <;>
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem tabFacts (K : ColourMid128 S a x i j k p sel keep t) (c : Nat) (hc : c < 5) :
    (supp ((midTabs.getD t []).getD c [])).Nodup ∧
    ∀ b, (b ∈ supp ((midTabs.getD t []).getD c []) ↔ b < 5 ∧ S.Uses (p + atomF a x i j k c) (atomF a x i j k b)) := by
  rw [← K.tg, tab5_get S p c hc]
  obtain ⟨nd, sf⟩ := suppFacts _ (U5_mem S (a := a) (x := x) (i := i) (j := j) (k := k) (p + atomF a x i j k c))
  refine ⟨nd, fun b => ?_⟩
  rw [sf b]
  constructor
  · rintro ⟨h5, hb⟩; exact ⟨h5, (bget_U5 S _ b h5).mp hb⟩
  · rintro ⟨h5, hb⟩; exact ⟨h5, (bget_U5 S _ b h5).mpr hb⟩

/-- Full supports of the midpoint colour (from its table), in the atoms of the first colour. -/
theorem colourFullM (K : ColourMid128 S a x i j k p sel keep t) (perm : List Nat) (hp : perm ∈ P96)
    (atom1 : Nat → Int) (hA : ∀ c, c < 5 → atomF a x i j k c = atom1 (perm.getD c 0))
    (u h b : Nat) (hu : u < 2) (hh : h < 5) (hb : b < 5) :
    b ∈ (fullCells (tabCells t) perm).getD (5 * u + h) [] ↔ S.Uses (p + atom1 h) (atom1 b) := by
  obtain ⟨pf1, pf2, pf3⟩ := permFacts perm (.inr hp)
  have hix := pf2 h hh
  have hbx := pf2 b hb
  have hi5 : idxOf perm h < 5 := by unfold idxOf; exact hix.1
  obtain ⟨_, tf⟩ := tabFacts K _ hi5
  rw [fullCells_get _ perm u h hu hh, tabCells_get t u _ K.ht hu hi5, mem_dedupN, List.mem_map]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  have hatom : atomF a x i j k (idxOf perm h) = atom1 h := by
    unfold idxOf; rw [hA _ hix.1, hix.2]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨c5, u'⟩ := (tf c).mp hc
    rw [hatom, hA c c5] at u'
    exact u'
  · intro u'
    refine ⟨perm.idxOf b, (tf _).mpr ⟨hbx.1, ?_⟩, hbx.2⟩
    rw [hatom, hA _ hbx.1, hbx.2]
    exact u'

section MidPair
variable {a2 x2 i2 j2 k2 f : Int} {sel1 : List (List (List Nat))}
  (K1 : Colour128 S a x i j k p sel1) (K2 : ColourMid128 S a2 x2 i2 j2 k2 f sel keep t)
  (perm : List Nat) (hp : perm ∈ P96)
  (hA : ∀ c, c < 5 → atomF a2 x2 i2 j2 k2 c = atomF a x i j k (perm.getD c 0))

include K2 in
theorem lay_dotM (l : Nat) (hl : l < 4) : (lay l).dot (bas128 S p f) =
    if l = 0 then p else if l = 1 then S.F - p else f := by
  have := midQ K2
  rw [lay_dot l hl]
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl|rfl|rfl|rfl <;> simp <;> omega

include K1 K2 hp hA in
theorem rowsSemM : ∀ n, n < (rowsM sel1 sel keep perm).length →
    ∃ cs, RowSem (atomF a x i j k) (bas128 S p f) ((rowsM sel1 sel keep perm).getD n dRaw) cs := by
  intro n hn
  have m := getD_mem dRaw _ n hn
  unfold rowsM rows89 at m
  rcases List.mem_append.mp m with m|m
  · exact colourSem K1 idP (.inl rfl) (atomF a x i j k) (fun c hc => by rw [idP_get c hc]) _ 0
      (by rw [lay_dot 0 (by omega)]; simp) (by rw [lay_dot 1 (by omega)]; simp) _ m
  · exact colourSemM K2 perm hp (atomF a x i j k) hA _
      (by rw [lay_dotM K2 2 (by omega)]; simp) (by rw [lay_dotM K2 3 (by omega)]; simp) _ m

include K1 K2 hp hA in
theorem fuMemM (L h b : Nat) (hL : L < 4) (hh : h < 5) (hb : b < 5) :
    b ∈ (fullsM sel1 t perm).getD (5 * L + h) [] ↔
      S.Uses ((lay L).dot (bas128 S p f) + atomF a x i j k h) (atomF a x i j k b) := by
  unfold fullsM fulls89
  rw [lay_dotM K2 L hL]
  rw [List.getD_eq_getElem?_getD]
  by_cases h2 : L < 2
  · rw [List.getElem?_append_left (by rw [fullCells_len]; omega), ← List.getD_eq_getElem?_getD]
    rw [colourFull K1 idP (.inl rfl) (atomF a x i j k) (fun c hc => by rw [idP_get c hc]) L h b h2 hh hb]
    rcases (show L = 0 ∨ L = 1 by omega) with rfl|rfl <;> simp [sideVal]
  · rw [List.getElem?_append_right (by rw [fullCells_len]; omega), fullCells_len,
      show 5 * L + h - 10 = 5 * (L - 2) + h by omega, ← List.getD_eq_getElem?_getD]
    rw [colourFullM K2 perm hp (atomF a x i j k) hA (L - 2) h b (by omega) hh hb]
    rcases (show L = 2 ∨ L = 3 by omega) with rfl|rfl <;> simp

include K1 K2 hp in
theorem fuShapeM (L h : Nat) (hL : L < 4) (hh : h < 5) :
    ((fullsM sel1 t perm).getD (5 * L + h) []).Nodup ∧
      ∀ d ∈ (fullsM sel1 t perm).getD (5 * L + h) [], d < 5 := by
  unfold fullsM fulls89
  rw [List.getD_eq_getElem?_getD]
  by_cases h2 : L < 2
  · rw [List.getElem?_append_left (by rw [fullCells_len]; omega), ← List.getD_eq_getElem?_getD]
    obtain ⟨pf1, pf2, _⟩ := permFacts idP (.inl rfl)
    rw [fullCells_get sel1 idP L h h2 hh]
    refine ⟨nodup_dedupN _, fun d hd => ?_⟩
    rw [mem_dedupN, List.mem_map] at hd
    obtain ⟨c, hc, rfl⟩ := hd
    obtain ⟨w, hw, hcw⟩ := List.mem_flatten.mp hc
    have hr : 5 * L + idxOf idP h < 10 := by have := (pf2 h hh).1; unfold idxOf; omega
    exact pf1 c (((cellFacts K1 _ hr).1 w hw).2 c hcw)
  · rw [List.getElem?_append_right (by rw [fullCells_len]; omega), fullCells_len,
      show 5 * L + h - 10 = 5 * (L - 2) + h by omega, ← List.getD_eq_getElem?_getD]
    obtain ⟨pf1, pf2, _⟩ := permFacts perm (.inr hp)
    have hi5 : idxOf perm h < 5 := by unfold idxOf; exact (pf2 h hh).1
    rw [fullCells_get _ perm (L - 2) h (by omega) hh, tabCells_get t _ _ K2.ht (by omega) hi5]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    refine ⟨nodup_dedupN _, fun d hd => ?_⟩
    rw [mem_dedupN, List.mem_map] at hd
    obtain ⟨c, hc, rfl⟩ := hd
    exact pf1 c ((tabFacts K2 _ hi5).2 c |>.mp hc).1

include K1 K2 hp in
/-- The three pure rows. -/
theorem pureRowsM :
    ((0, 0, [1]) ∈ rowsM sel1 sel keep perm ∧ ∀ y ∈ rowsM sel1 sel keep perm, y.1 = 0 → y.2.1 = 0 → y.2.2 = [1]) ∧
    ∀ L, L = 2 ∨ L = 3 → ((L, perm.getD 0 0, [perm.getD 1 0]) ∈ rowsM sel1 sel keep perm ∧
      ∀ y ∈ rowsM sel1 sel keep perm, y.1 = L → y.2.1 = perm.getD 0 0 → y.2.2 = [perm.getD 1 0]) := by
  obtain ⟨pf1, _, _⟩ := permFacts perm (.inr hp)
  have i0 := idx_first perm (.inr hp)
  have s1 := sel0 K1
  have s2 := K2.h0
  have k0 := K2.k0
  have m0 : ∀ t, t < 2 → (maskD sel keep).getD (5 * t + 0) [] = [[1]] := by
    intro t ht; rw [maskD_get sel keep t 0 ht (by omega), k0, if_pos rfl, s2]
  refine ⟨⟨?_, ?_⟩, fun L hL => ⟨?_, ?_⟩⟩
  · unfold rowsM rows89 colourRows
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
  · unfold rowsM rows89
    apply List.mem_append_right
    have h0 := pf1 0 (by omega)
    unfold colourRows
    rcases hL with rfl|rfl
    · apply List.mem_append_left
      apply List.mem_flatMap.mpr
      refine ⟨perm.getD 0 0, by simp only [List.mem_cons, List.mem_nil_iff, or_false]; omega, ?_⟩
      have := m0 0 (by omega)
      rw [i0]; simp only [Nat.mul_zero, Nat.zero_add] at this; rw [this]
      simp only [cellRows, List.map_cons, List.map_nil, List.mem_singleton]
    · apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨perm.getD 0 0, by simp only [List.mem_cons, List.mem_nil_iff, or_false]; omega, ?_⟩
      have := m0 1 (by omega)
      rw [i0]; simp only [Nat.mul_one, Nat.add_zero] at this; rw [this]
      simp only [cellRows, List.map_cons, List.map_nil, List.mem_singleton]
  · intro y hy e1 e2
    obtain ⟨_, _, t, ht, w, hw, ey, ew⟩ := rowsShape perm y hy
    rw [e1] at hw ey ew; rw [e2] at hw
    have nl : ¬ (L < 2) := by omega
    simp only [nl, if_false] at hw ey ew
    rw [i0, m0 t ht] at hw
    simp at hw; subst hw; rw [ew]; rfl

set_option maxHeartbeats 2000000 in
include K1 K2 hp hA in
/-- **A passing midpoint certificate contradicts the two single-cell colours.** -/
theorem midFalse (ch : List Step) (ok : midOK sel1 sel keep t perm ch = true) : False := by
  have fr := K1.C.fr
  have exS := rowsSemM K1 K2 perm hp hA
  let cs : Nat → List Int := fun n => if h : n < (rowsM sel1 sel keep perm).length then Classical.choose (exS n h) else []
  have hrow : ∀ n, n < (rowsM sel1 sel keep perm).length → RowSem (atomF a x i j k) (bas128 S p f) ((rowsM sel1 sel keep perm).getD n dRaw) (cs n) := by
    intro n hn
    have := Classical.choose_spec (exS n hn)
    simp only [cs, dif_pos hn]
    exact this
  have hat : ∀ c, c < 5 → S.mem ((atomF a x i j k) c) := fun c hc => (atomF_atom S fr c hc).1
  have hq1 := cell_q K1.C
  have hT : ∀ t ∈ T89, ¬ S.mem (t.dot (bas128 S p f)) := by
    intro t ht
    simp only [T89, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl
    · rw [lay_dot 0 (by omega)]; simpa using K1.C.hp.1.1
    · rw [lay_dot 1 (by omega)]; simpa using hq1.1.1
    · rw [lay_dotM K2 2 (by omega)]; simpa using K2.C.hp.1.1
    · rw [lay_dotM K2 3 (by omega)]; simpa using K2.C.hp.1.1
    · simpa [V3.dot, bas128] using S.gap
  have hforb : ∀ y ∈ forb89 (fullsM sel1 t perm), ¬ S.mem (y.1.dot (bas128 S p f) + (atomF a x i j k) y.2.1 - (atomF a x i j k) y.2.2) := by
    intro y hy
    simp only [forb89, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_cons,
      List.mem_nil_iff, or_false, Bool.not_eq_true', List.contains_iff_mem] at hy
    obtain ⟨l, hl, h, hh, b, ⟨hb, nb⟩, rfl⟩ := hy
    have l4 : l < 4 := by omega
    have h5 : h < 5 := by omega
    have b5 : b < 5 := by omega
    intro m
    have := (fuMemM K1 K2 perm hp hA l h b l4 h5 b5).mpr (by unfold Uses; simpa using m)
    exact absurd (List.elem_iff.mpr this) (by simpa using nb)
  have hcs0 : ∀ n, n < (rowsM sel1 sel keep perm).length → ∀ a' ∈ ((rowsM sel1 sel keep perm).getD n dRaw).2.2,
      valOf (rowsM sel1 sel keep perm) cs (var8 n a') = (cs n).getD (((rowsM sel1 sel keep perm).getD n dRaw).2.2.idxOf a') 1 :=
    fun n hn a' ha' => valOf_word (atomF a x i j k) (bas128 S p f) _ cs hrow n hn a' ha'
  obtain ⟨⟨pe1, pa1⟩, pe2⟩ := pureRowsM K1 K2 perm hp
  obtain ⟨pf1, pf2, pf3⟩ := permFacts perm (.inr hp)
  have pureβ : ∀ L0 a0 ax, L0 < 4 → (L0, a0, [ax]) ∈ rowsM sel1 sel keep perm →
      (∀ y ∈ rowsM sel1 sel keep perm, y.1 = L0 → y.2.1 = a0 → y.2.2 = [ax]) →
      let n0 := (rowsM sel1 sel keep perm).findIdx (fun y => y.1 == L0 && y.2.1 == a0)
      (lay L0).dot (bas128 S p f) + atomF a x i j k a0 =
        valOf (rowsM sel1 sel keep perm) cs (var8 n0 ax) * atomF a x i j k ax := by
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
  have hbeta : ∀ n, n < (rowsM sel1 sel keep perm).length → ∀ a' ∈ ((rowsM sel1 sel keep perm).getD n dRaw).2.2,
      ∀ b ∈ betasM (rowsM sel1 sel keep perm) perm, b.1 = a' →
      ((fullsM sel1 t perm).getD (5 * ((rowsM sel1 sel keep perm).getD n dRaw).1 +
        ((rowsM sel1 sel keep perm).getD n dRaw).2.1) []).length = 2 →
      valOf (rowsM sel1 sel keep perm) cs (var8 b.2.1 a') ≥ valOf (rowsM sel1 sel keep perm) cs (var8 n a') +
        (if ((fullsM sel1 t perm).getD (5 * ((rowsM sel1 sel keep perm).getD n dRaw).1 +
          ((rowsM sel1 sel keep perm).getD n dRaw).2.1) []).contains b.2.2 then 0 else 1) := by
    intro n hn a' ha' b hb hba hl2
    have ym := getD_mem dRaw _ n hn
    obtain ⟨L4, h5, _⟩ := rowsShape perm _ ym
    generalize hy : (rowsM sel1 sel keep perm).getD n dRaw = y at ha' hl2 ⊢ L4 h5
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
    generalize hw : (lay L).dot (bas128 S p f) + atomF a x i j k h = w at he
    have hwe : w = ca * atomF a x i j k a' + rest := by rw [he, hsplit]
    obtain ⟨fnd, flt⟩ := fuShapeM K1 K2 perm hp L h L4 h5
    have fm := fun d (hd : d < 5) => fuMemM K1 K2 perm hp hA L h d L4 h5 hd
    rw [hw] at fm
    have aIn : a' ∈ (fullsM sel1 t perm).getD (5 * L + h) [] := by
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
    have hcont : ∀ d, d < 5 → ((((fullsM sel1 t perm).getD (5 * L + h) []).contains d) = true ↔
        S.Uses w (atomF a x i j k d)) := fun d hd => by rw [List.contains_iff_mem]; exact fm d hd
    have e0 := hA 0 (by omega)
    have e1 := hA 1 (by omega)
    simp only [atomF, List.getD_cons_zero, List.getD_cons_succ] at e0 e1
    have midCase : ∀ L0, (L0 = 2 ∨ L0 = 3) → a' = perm.getD 1 0 →
        valOf (rowsM sel1 sel keep perm) cs
          (var8 ((rowsM sel1 sel keep perm).findIdx (fun y => y.1 == L0 && y.2.1 == perm.getD 0 0)) (perm.getD 1 0)) ≥
        ca + (if ((fullsM sel1 t perm).getD (5 * L + h) []).contains (perm.getD 0 0) then 0 else 1) := by
      intro L0 hL0 hax
      subst hax
      have hβ := pureβ L0 (perm.getD 0 0) (perm.getD 1 0) (by omega) (pe2 L0 hL0).1 (pe2 L0 hL0).2
      simp only at hβ
      rw [lay_dotM K2 L0 (by omega)] at hβ
      simp only [show L0 ≠ 0 by omega, show L0 ≠ 1 by omega, if_false] at hβ
      obtain ⟨le, lt⟩ := betaLeM K2.C _ (by rw [e0, e1]; exact hβ) w ca rest
        (by rw [e1]; exact hwe) hrest _ (atomF_atom S fr z z5) (by rw [e1]; exact hzx)
        (by rw [e1]; exact two) hzu
      split
      · omega
      · rename_i hc
        have := lt (fun u => hc ((hcont _ (pf1 0 (by omega))).mpr (by rw [e0] at u; exact u)))
        omega
    simp only [betasM, betas, firstRow, List.cons_append, List.nil_append, List.mem_cons,
      List.mem_nil_iff, or_false] at hb
    rcases hb with rfl|rfl|rfl
    · simp only at hba ⊢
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
      exact midCase 2 (.inl rfl) rfl
    · simp only at hba ⊢
      subst hba
      exact midCase 3 (.inr rfl) rfl
  exact coreG_sound (atomF a x i j k) (bas128 S p f) (rowsM sel1 sel keep perm) cs hrow
    (fullsM sel1 t perm) _ hbeta S.mem S.zero (fun _ _ => S.add) hT hforb hat ch ok

end MidPair
end P20.Chk

namespace P20.Chk

theorem mid89_len : mid89.length = 121 := by decide

theorem groupSound (u : Nat) (perm : List Nat) (g : List MEntry) (wit : List Nat)
    (h : groupOK u perm g wit = true) (m : Nat) (hm : m < 121) :
    ∃ e ∈ g, e.keep.getD 0 false = true ∧ midOK (sel89.getD u []) e.pat e.keep e.t perm e.ch = true ∧
      (mid89.getD m (0, [])).1 = e.t ∧ agreeK (mid89.getD m (0, [])).2 e.pat e.keep = true := by
  unfold groupOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hz : m < (mid89.zip wit).length := by simp [mid89_len, h2]; omega
  have hmem := List.getElem_mem hz
  have hc := h3 _ hmem
  rw [List.getElem_zip] at hc
  obtain ⟨hlt, ht, hag⟩ := hc
  simp only at hlt ht hag
  have hg : g.getD wit[m] dME = g[wit[m]] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
  rw [hg] at ht hag
  have hm' : mid89.getD m (0, []) = mid89[m] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [mid89_len]; omega)]; rfl
  refine ⟨g[wit[m]], List.getElem_mem hlt, ?_⟩
  have he := h1 _ (List.getElem_mem hlt)
  try simp only [Bool.and_eq_true] at he
  rw [hm']
  exact ⟨he.1, he.2, ht, hag⟩

theorem maskD_agree (sel pat : List (List (List Nat))) (keep : List Bool) (h : agreeK sel pat keep = true) :
    maskD pat keep = maskD sel keep := by
  unfold agreeK at h
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  have e : ∀ r ∈ [0, 1, 2, 3, 4], (if keep.getD r false then pat.getD r [] else []) =
      (if keep.getD r false then sel.getD r [] else []) := by
    intro r hr
    rcases h r hr with h | h
    · rw [h]; rfl
    · rw [h]
  unfold maskD
  simp only
  rw [List.map_congr_left e]

theorem mem_M121 (t : Nat) (s : List (List (List Nat))) (h : (t, s) ∈ M121) : s ∈ selsOf (midTabs.getD t []) := by
  simp only [M121, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq] at h
  obtain ⟨t', _, s', ⟨hs, _⟩, rfl, rfl⟩ := h
  exact hs

theorem mid89_h0 : ∀ y ∈ mid89, y.2.getD 0 [] = [[1]] := by decide

end P20.Chk
