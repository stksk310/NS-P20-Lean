module

public import P20.SingleCell.Bound133
public import P20.SingleCell.Real123

@[expose] public section

/-!
# E133S BoundSem133: the bound edges are valid in a real E88 configuration

For a single cell `Cell88` (E88 setting: `p + a = μ x` the only entry of `{p, q}`), every edge of
`boundEdges` holds for every real valuation of a covered certificate (`boundSem133`). The four
kinds are proved by the support transfer of E130P §9.1 (lemma T) and E131P checkpoint 01 §3, with
no critical indices:

* A′ (`eA`): `[V]_x ≥ μ` gives `V - (p+a) ∈ S`, so `a, x ∈ U(V)` (`V ≠ p+a` by `onlyQ`).
* X1 (`eX`): `[V]_x ≥ μ+1` gives `V - (p+x) - a ∈ S`, so `U(p+x) ∪ {a,x} ⊆ U(V)`.
* PW1x (`ePx`): `V = ν x`, `ν ≤ μ` and `t ∈ U(V)`, `t ≠ x`, give `t ∈ U(p+a) = {x}`.
* PW1 (`ePP`): `V₁ = ν c` a two-support split row, `V₂ = ν' c` with another letter `t`, `ν' < ν`,
  give a real word of `V₁` with both letters, against the split rule (`RowSpec`).
-/
namespace P20.Chk
open P20 P20.NS

theorem mkWordsFrom_mem : ∀ (rs : List (Nat × List Nat)) (n : Nat) (w : Word), w ∈ mkWordsFrom n rs →
    ∃ y ∈ rs, ∃ n', w = ⟨decide (5 ≤ y.1), y.1 % 5, coOf y.2 n'⟩
  | [], _, _, h => by simp [mkWordsFrom] at h
  | (r, s) :: rest, n, w, h => by
    simp only [mkWordsFrom, List.mem_cons] at h
    rcases h with rfl|h
    · exact ⟨(r, s), by simp, n, rfl⟩
    · obtain ⟨y, hy, n', e⟩ := mkWordsFrom_mem rest _ w h
      exact ⟨y, by simp [hy], n', e⟩

theorem muOf_mem {W : List Word} {m : Nat} (h : muOf W = some m) : ⟨false, 0, [(1, m)]⟩ ∈ W := by
  unfold muOf at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; simp
  · simp at h

theorem pureOf_eq {w : Word} {cv : Nat × Nat} (h : pureOf w = some cv) : w.co = [cv] := by
  unfold pureOf at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp at h

theorem coOf_single {s : List Nat} {n : Nat} {cv : Nat × Nat} (h : coOf s n = [cv]) : s = [cv.1] := by
  match s, h with
  | [c], h => simp [coOf] at h; rw [← h]
  | c :: d :: s, h => simp [coOf] at h
  | [], h => simp [coOf] at h

theorem rowOf_eq (r : Nat) (hr : r < 10) (n : Nat) (co : List (Nat × Nat)) :
    rowOf ⟨decide (5 ≤ r), r % 5, co⟩ = r := by
  unfold rowOf; by_cases h : 5 ≤ r <;> simp [h] <;> omega

theorem twoBits : ∀ R ∈ allVecs, 2 ≤ cntT R → ∀ c, ∃ t, t < 5 ∧ t ≠ c ∧ bget R t = true := by
  have h : allVecs.all (fun R => !decide (2 ≤ cntT R) || [0, 1, 2, 3, 4, 5].all fun c =>
      [0, 1, 2, 3, 4].any fun t => t != c && bget R t) = true := by decide +kernel
  intro R hR h2 c
  rw [List.all_eq_true] at h
  have := h R hR
  simp only [h2, decide_true, Bool.not_true, Bool.false_or, List.all_eq_true] at this
  by_cases hc : c < 6
  · have := this c (by simp; omega)
    simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne] at this
    obtain ⟨t, ht, ne, hb⟩ := this
    exact ⟨t, by simp at ht; omega, ne, hb⟩
  · have := this 5 (by simp)
    simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne] at this
    obtain ⟨t, ht, -, hb⟩ := this
    exact ⟨t, by simp at ht; omega, by simp at ht; omega, hb⟩

theorem famDP : ∀ R ∈ allVecs, cntT R = 2 → ∀ f ∈ options (supp R), ∀ c, c < 5 → [c] ∈ f →
    isDP f = true := by
  have h : allVecs.all (fun R => cntT R != 2 || (options (supp R)).all fun f =>
      [0, 1, 2, 3, 4].all fun c => !f.contains [c] || isDP f) = true := by decide +kernel
  intro R hR h2 f hf c hc hm
  rw [List.all_eq_true] at h
  have := h R hR
  simp only [h2, bne_self_eq_false, Bool.false_or, List.all_eq_true] at this
  have := this f hf c (by simp; omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at this
  rcases this with h|h
  · simp only [List.elem_eq_mem, decide_eq_false_iff_not] at h; exact absurd hm h
  · exact h

variable {S : NS} {a x i j k p : Int}

theorem atomMem (fr : S.Frame a x i j k) (c : Nat) : S.mem (atomF a x i j k c) := by
  by_cases hc : c < 5
  · exact (atomF_atom S fr c hc).1
  · have : atomF a x i j k c = 0 := by
      unfold atomF; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
    rw [this]; exact S.zero

def coSum (atom val : Nat → Int) (co : List (Nat × Nat)) : Int := (co.map fun y => val y.2 * atom y.1).sum

theorem coMem (fr : S.Frame a x i j k) (val : Nat → Int) :
    ∀ co : List (Nat × Nat), (∀ y ∈ co, 0 ≤ val y.2) → S.mem (coSum (atomF a x i j k) val co)
  | [], _ => by simp [coSum]; exact S.zero
  | y :: rest, h => by
    have h1 := intMem S.mem S.zero (fun _ _ => S.add) (atomMem fr y.1) (h y (by simp))
    have h2 := coMem fr val rest (fun z hz => h z (by simp [hz]))
    simp only [coSum, List.map_cons, List.sum_cons] at h2 ⊢
    exact S.add h1 h2

theorem coSubMem (fr : S.Frame a x i j k) (val : Nat → Int) :
    ∀ co : List (Nat × Nat), (∀ y ∈ co, 0 ≤ val y.2) → ∀ y0 ∈ co, ∀ kk : Int, 0 ≤ kk → kk ≤ val y0.2 →
      S.mem (coSum (atomF a x i j k) val co - kk * atomF a x i j k y0.1)
  | [], _, y0, h, _, _, _ => by simp at h
  | y :: rest, h, y0, hy, kk, k0, kl => by
    simp only [coSum, List.map_cons, List.sum_cons] at *
    rcases List.mem_cons.mp hy with rfl|hy
    · have h1 := intMem S.mem S.zero (fun _ _ => S.add) (atomMem fr y0.1) (show 0 ≤ val y0.2 - kk by omega)
      have h2 := coMem fr val rest (fun z hz => h z (by simp [hz]))
      unfold coSum at h2
      have := S.add h1 h2
      rw [Int.sub_mul] at this
      rw [show val y0.2 * atomF a x i j k y0.1 + (rest.map fun y => val y.2 * atomF a x i j k y.1).sum -
          kk * atomF a x i j k y0.1 = val y0.2 * atomF a x i j k y0.1 - kk * atomF a x i j k y0.1 +
          (rest.map fun y => val y.2 * atomF a x i j k y.1).sum by omega]
      exact this
    · have h1 := intMem S.mem S.zero (fun _ _ => S.add) (atomMem fr y.1) (h y (by simp))
      have h2 := coSubMem fr val rest (fun z hz => h z (by simp [hz])) y0 hy kk k0 kl
      unfold coSum at h2
      have := S.add h1 h2
      rw [show val y.2 * atomF a x i j k y.1 + (rest.map fun y => val y.2 * atomF a x i j k y.1).sum -
          kk * atomF a x i j k y0.1 = val y.2 * atomF a x i j k y.1 +
          ((rest.map fun y => val y.2 * atomF a x i j k y.1).sum - kk * atomF a x i j k y0.1) by omega]
      exact this

theorem lenOfGetD {α : Type} {l : List (List α)} {r : Nat} {s : α} (h : s ∈ l.getD r []) : r < l.length := by
  apply Classical.byContradiction; intro hr
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h; simp at h

theorem wordInfo (c sel : List (List (List Nat))) (hcov : covered c sel = true) (w : Word)
    (hw : w ∈ wordsOf c) : ∃ r s n, r < 10 ∧ s ∈ sel.getD r [] ∧ w = ⟨decide (5 ≤ r), r % 5, coOf s n⟩ := by
  obtain ⟨y, hy, n, rfl⟩ := mkWordsFrom_mem _ 0 w hw
  obtain ⟨-, hm⟩ := pairsFrom_mem c 0 y hy
  simp only [Nat.sub_zero] at hm
  have hl : c.length ≤ 10 := by simp only [covered, Bool.and_eq_true, decide_eq_true_eq] at hcov; exact hcov.1
  exact ⟨y.1, y.2, n, by have := lenOfGetD hm; omega, covered_mem c sel hcov _ _ hm, rfl⟩

theorem coSum_single (atom val : Nat → Int) (cv : Nat × Nat) : coSum atom val [cv] = val cv.2 * atom cv.1 := by
  simp [coSum]

section
variable (C : Cell88 S a x i j k p)
include C

/-- A row other than `(p,a)` does not have the value `p + a`. -/
theorem rvNeD (r : Nat) (hr : r < 10) (h0 : r ≠ 0) : rv p (S.F - p) a x i j k r ≠ p + a := by
  intro e
  have e0 : rv p (S.F - p) a x i j k r = rv p (S.F - p) a x i j k 0 := by
    rw [e]; simp [rv, sideVal, atomF]
  obtain ⟨hl, hm⟩ := rv_inj C r 0 hr (by omega) h0 e0
  have r5 : 5 ≤ r := by simp at hl; omega
  have hs : r % 5 < 5 := Nat.mod_lt _ (by omega)
  apply C.onlyQ (atomF a x i j k (r % 5)) x
  refine ⟨cell_q C, atomF_atom S C.fr _ hs, ?_⟩
  have : S.F - p + atomF a x i j k (r % 5) = p + a := by
    unfold rv sideVal at e; simp [r5] at e; exact e
  rw [this]; exact C.cell.2.2

theorem usesOfPF {V : Int} (hV : S.mem (V - (p + a))) (ne : V ≠ p + a) : S.Uses V a := by
  have pos := S.pos hV
  have := C.hp.1.2 _ hV (by omega)
  unfold Uses; rw [show V - a = p + (V - (p + a)) by omega]; exact this

theorem eA (r : Nat) (hr : r < 10) (h0 : r ≠ 0) (val : Nat → Int) (co : List (Nat × Nat))
    (hV : rv p (S.F - p) a x i j k r = coSum (atomF a x i j k) val co) (hpos : ∀ y ∈ co, 1 ≤ val y.2)
    (v m : Nat) (hm : (1, v) ∈ co) (hμ : p + a = val m * x)
    (hb : ¬ (bget (U5 S a x i j k (rv p (S.F - p) a x i j k r)) 0 = true ∧
      bget (U5 S a x i j k (rv p (S.F - p) a x i j k r)) 1 = true)) : val m ≥ val v + 1 := by
  apply Classical.byContradiction; intro lt
  have h0' : ∀ y ∈ co, 0 ≤ val y.2 := fun y hy => by have := hpos y hy; omega
  have hv1 : 1 ≤ val v := hpos _ hm
  have hμ0 : 0 ≤ val m := by
    apply Classical.byContradiction; intro hn
    have : val m * x < 0 := Int.mul_neg_of_neg_of_pos (by omega) C.fr.hx.2.1
    have := C.fr.ha.2.1; have := S.pfPositive C.hp.1; omega
  have m1 := coSubMem C.fr val co h0' _ hm (val m) hμ0 (by dsimp only; omega)
  have m2 := coSubMem C.fr val co h0' _ hm 1 (by omega) (by dsimp only; omega)
  simp only [atomF, List.getD_cons_succ, List.getD_cons_zero] at m1 m2
  rw [← hV] at m1 m2
  apply hb
  constructor
  · rw [bget_U5 S _ 0 (by omega)]
    exact usesOfPF C (by rw [hμ]; exact m1) (rvNeD C r hr h0)
  · rw [bget_U5 S _ 1 (by omega)]; unfold Uses; simpa [atomF] using m2

theorem eX (r : Nat) (hr : r < 10) (val : Nat → Int) (co : List (Nat × Nat))
    (hV : rv p (S.F - p) a x i j k r = coSum (atomF a x i j k) val co) (hpos : ∀ y ∈ co, 1 ≤ val y.2)
    (v m : Nat) (hm : (1, v) ∈ co) (hμ : p + a = val m * x)
    (hb : needOK (tabOf S a x i j k p (S.F - p)) (U5 S a x i j k (rv p (S.F - p) a x i j k r)) = false) :
    val m ≥ val v := by
  apply Classical.byContradiction; intro lt
  have h0' : ∀ y ∈ co, 0 ≤ val y.2 := fun y hy => by have := hpos y hy; omega
  have hμ0 : 0 ≤ val m := by
    apply Classical.byContradiction; intro hn
    have : val m * x < 0 := Int.mul_neg_of_neg_of_pos (by omega) C.fr.hx.2.1
    have := C.fr.ha.2.1; have := S.pfPositive C.hp.1; omega
  have m1 := coSubMem C.fr val co h0' _ hm (val m + 1) (by omega) (by dsimp only; omega)
  simp only [atomF, List.getD_cons_succ, List.getD_cons_zero] at m1
  rw [← hV] at m1
  generalize hVd : rv p (S.F - p) a x i j k r = V at m1 hb
  have e1 : V - (val m + 1) * x = V - (p + a) - x := by rw [hμ, Int.add_mul]; omega
  rw [e1] at m1
  have hx := C.fr.hx
  have mA : S.mem (V - (p + a)) := by
    have := S.add m1 hx.1; rw [show V - (p + a) - x + x = V - (p + a) by omega] at this; exact this
  have ua : S.Uses V a := usesOfPF C mA (by have := S.pos m1; have := hx.2.1; omega)
  have ux : S.Uses V x := by
    unfold Uses; rw [show V - x = V - (p + a) + (p + a - x) by omega]
    exact S.add mA (by have := S.atSingle C.hp.1 C.fr.ha C.cell.2.2; unfold Uses at this; exact this)
  have mPX : S.mem (V - (p + x)) := by
    have := S.add m1 C.fr.ha.1; rw [show V - (p + a) - x + a = V - (p + x) by omega] at this; exact this
  unfold needOK at hb
  rw [List.all_eq_false] at hb
  obtain ⟨e, he, hn⟩ := hb
  have he5 : e < 5 := by simp at he; omega
  have hR : bget (U5 S a x i j k V) e = false := by
    cases h : bget (U5 S a x i j k V) e
    · rfl
    · rw [h] at hn; simp at hn
  have hor : bget ((tabOf S a x i j k p (S.F - p)).getD 1 []) e = true ∨ e = 0 ∨ e = 1 := by
    by_cases h1 : bget ((tabOf S a x i j k p (S.F - p)).getD 1 []) e = true
    · exact .inl h1
    · by_cases e0 : e = 0
      · exact .inr (.inl e0)
      · by_cases e1 : e = 1
        · exact .inr (.inr e1)
        · exfalso
          have h1' : bget ((tabOf S a x i j k p (S.F - p)).getD 1 []) e = false := by simpa using h1
          have : (e == 0) = false := by simpa using e0
          have : (e == 1) = false := by simpa using e1
          simp_all
  rw [tabOf_get S p (S.F - p) 1 (by omega)] at hor
  apply absurd hR; rw [Bool.not_eq_false, bget_U5 S _ e he5]
  rcases hor with h|rfl|rfl
  · rw [bget_U5 S _ e he5] at h
    unfold Uses at h ⊢
    have := S.add h mPX
    rw [show rv p (S.F - p) a x i j k 1 = p + x by simp [rv, sideVal, atomF]] at this
    rw [show V - atomF a x i j k e = p + x - atomF a x i j k e + (V - (p + x)) by omega]; exact this
  · exact ua
  · exact ux

theorem ePx (r : Nat) (val : Nat → Int) (v m : Nat)
    (hV : rv p (S.F - p) a x i j k r = val v * x)
    (h2 : 2 ≤ cntT (U5 S a x i j k (rv p (S.F - p) a x i j k r))) (hμ : p + a = val m * x) :
    val v ≥ val m + 1 := by
  apply Classical.byContradiction; intro lt
  obtain ⟨t, ht, tx, hb⟩ := twoBits _ (U5_mem S _) h2 1
  rw [bget_U5 S _ t ht] at hb
  unfold Uses at hb
  have hm := S.add (intMem S.mem S.zero (fun _ _ => S.add) C.fr.hx.1 (show 0 ≤ val m - val v by omega)) hb
  have b0 : bget (U5 S a x i j k (p + a)) t = true := by
    rw [bget_U5 S _ t ht]; unfold Uses
    rw [show p + a - atomF a x i j k t = (val m - val v) * x +
      (rv p (S.F - p) a x i j k r - atomF a x i j k t) by rw [hV, hμ, Int.sub_mul]; omega]
    exact hm
  rw [row0 C] at b0
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    simp [bget] at b0 tx

theorem ePP (r1 r2 : Nat) (c : Nat) (hc : c < 5) (val : Nat → Int) (v v2 : Nat)
    (h1 : rv p (S.F - p) a x i j k r1 = val v * atomF a x i j k c)
    (h2 : rv p (S.F - p) a x i j k r2 = val v2 * atomF a x i j k c) (hv : 1 ≤ val v)
    (c1 : cntT (U5 S a x i j k (rv p (S.F - p) a x i j k r1)) = 2)
    (c2 : 2 ≤ cntT (U5 S a x i j k (rv p (S.F - p) a x i j k r2)))
    (f : List (List Nat)) (hf : [c] ∈ f) (sp : RowSpec S a x i j k (rv p (S.F - p) a x i j k r1) f) :
    val v2 ≥ val v := by
  apply Classical.byContradiction; intro lt
  have fr := C.fr
  generalize hV1 : rv p (S.F - p) a x i j k r1 = V1 at h1 c1 sp
  generalize hV2 : rv p (S.F - p) a x i j k r2 = V2 at h2 c2
  have cm := atomMem fr c
  obtain ⟨t, ht, tc, hbt⟩ := twoBits _ (U5_mem S _) c2 c
  have ut2 : S.Uses V2 (atomF a x i j k t) := (bget_U5 S _ t ht).mp hbt
  have ut1 : bget (U5 S a x i j k V1) t = true := by
    rw [bget_U5 S _ t ht]; unfold Uses at ut2 ⊢
    have := S.add (intMem S.mem S.zero (fun _ _ => S.add) cm (show 0 ≤ val v - val v2 by omega)) ut2
    rw [show V1 - atomF a x i j k t = (val v - val v2) * atomF a x i j k c + (V2 - atomF a x i j k t) by
      rw [h1, h2, Int.sub_mul]; omega]
    exact this
  have uc1 : bget (U5 S a x i j k V1) c = true := by
    rw [bget_U5 S _ c hc]; unfold Uses
    rw [show V1 - atomF a x i j k c = (val v - 1) * atomF a x i j k c by rw [h1, Int.sub_mul]; omega]
    exact intMem S.mem S.zero (fun _ _ => S.add) cm (by omega)
  obtain ⟨w, hw, wc, hall⟩ := cntTwo _ (U5_mem S _) c1 c hc uc1
  have dp := famDP _ (U5_mem S _) c1 f sp.1 c hc hf
  obtain ⟨A, X, I, J, K, eV2, bt⟩ := exWord S fr t ht ut2
  obtain ⟨A', X', I', J', K', ew, hcpos, hkeep⟩ := addWord (a := a) (x := x) (i := i) (j := j) (k := k)
    A X I J K c hc (val v - val v2).toNat
  have eV1 : V1 = word5 a x i j k A' X' I' J' K' := by
    rw [ew, ← eV2, h1, h2, Int.toNat_of_nonneg (by omega), Int.sub_mul]; omega
  have sub := wordSub S fr eV1
  simp only [subRow, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at sub
  have eq : posRow A' X' I' J' K' = U5 S a x i j k V1 := by
    apply rowExt _ (posRow_mem _ _ _ _ _) _ (U5_mem S _)
    intro e he
    cases hp : bget (posRow A' X' I' J' K') e
    · cases hu : bget (U5 S a x i j k V1) e
      · rfl
      · exfalso
        rcases (hall e he).mp hu with rfl|rfl
        · rw [hcpos (by omega)] at hp; exact absurd hp (by decide)
        · have := (hall t ht).mp ut1
          rcases this with h|h
          · exact tc h
          · subst h; rw [hkeep _ ht bt] at hp; exact absurd hp (by decide)
    · rcases sub e (by simp [idx5]; omega) with h|h
      · rw [hp] at h; exact absurd h (by decide)
      · exact h.symm
  exact sp.2.2 dp ⟨A', X', I', J', K', eV1, by rw [eq]⟩

/-- **The bound edges hold in a real E88 configuration.** -/
theorem boundSem133 (sel : List (List (List Nat)))
    (spec : ∀ r, r < 10 → RowSpec S a x i j k (rv p (S.F - p) a x i j k r) (sel.getD r [])) :
    BoundSem (atomF a x i j k) p (S.F - p) (tabOf S a x i j k p (S.F - p)) sel := by
  intro c hcov val _ hws e he
  unfold boundEdges at he
  split at he
  case h_2 => simp at he
  rename_i m hmu
  have w0 := muOf_mem hmu
  have hμ : p + a = val m * x := by
    have := (hws _ w0).1; unfold wordOK at this; simpa [sideVal, atomF] using this
  have dat : ∀ w ∈ wordsOf c, ∃ r s n, r < 10 ∧ s ∈ sel.getD r [] ∧
      w = ⟨decide (5 ≤ r), r % 5, coOf s n⟩ ∧ rowOf w = r ∧
      rv p (S.F - p) a x i j k r = coSum (atomF a x i j k) val (coOf s n) ∧
      (∀ y ∈ coOf s n, 1 ≤ val y.2) := by
    intro w hw
    obtain ⟨r, s, n, hr, hs, rfl⟩ := wordInfo c sel hcov w hw
    refine ⟨r, s, n, hr, hs, rfl, rowOf_eq r hr n _, ?_, ?_⟩
    · have := (hws _ hw).1; unfold wordOK at this; exact this
    · intro y hy
      have := (hws _ hw).2 y hy
      have : (1 : Int) ≤ lbOf ⟨decide (5 ≤ r), r % 5, coOf s n⟩ := by unfold lbOf; split <;> omega
      omega
  rw [List.mem_flatMap] at he
  obtain ⟨w, hw, he⟩ := he
  obtain ⟨r, s, n, hr, hs, rfl, hrow, hV, hpos⟩ := dat w hw
  have hU := tabOf_get S p (S.F - p) r hr (a := a) (x := x) (i := i) (j := j) (k := k)
  simp only [List.mem_append] at he
  rcases he with (he|he)|he
  · -- A′ and X1
    unfold edgesX at he
    rw [hrow] at he
    split at he
    · simp at he
    rename_i h0
    have h0' : r ≠ 0 := by simpa using h0
    rw [List.mem_flatMap] at he
    obtain ⟨⟨c0, v⟩, hcv, he⟩ := he
    split at he
    · rename_i hc1
      have : c0 = 1 := by simpa using hc1
      subst this
      rw [hU] at he
      rcases List.mem_append.mp he with he|he
      · split at he
        · rename_i hb
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; subst he
          unfold edgeOK
          exact eA C r hr h0' val _ hV hpos v m hcv hμ (fun ⟨b0, b1⟩ => by rw [b0, b1] at hb; simp at hb)
        · simp at he
      · split at he
        · rename_i hb
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; subst he
          unfold edgeOK; dsimp only
          have := eX C r hr val _ hV hpos v m hcv hμ (by simpa using hb)
          omega
        · simp at he
    · simp at he
  · -- PW1x
    unfold edgesPx at he
    split at he
    · rename_i c0 v hp
      have hco := pureOf_eq hp
      simp only at hco
      have hs1 := coOf_single hco
      rw [hco, coSum_single] at hV
      split at he
      · rename_i hcond
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at hcond
        obtain ⟨⟨-, rfl⟩, h2⟩ := hcond
        rw [hrow, hU] at h2
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; subst he
        unfold edgeOK
        exact ePx C r val v m (by simpa [atomF] using hV) h2 hμ
      · simp at he
    · simp at he
  · -- PW1 pairs
    unfold edgesPP at he
    split at he
    · rename_i c0 v hp
      have hco := pureOf_eq hp
      simp only at hco
      have hs1 := coOf_single hco
      rw [hco, coSum_single] at hV
      split at he
      · rename_i hcond
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hcond
        obtain ⟨⟨-, -⟩, h2⟩ := hcond
        rw [hrow, hU] at h2
        rw [List.mem_flatMap] at he
        obtain ⟨w2, hw2, he⟩ := he
        obtain ⟨r2, s2, n2, hr2, hs2, rfl, hrow2, hV2, hpos2⟩ := dat w2 hw2
        split at he
        · rename_i c2 v2 hp2
          have hco2 := pureOf_eq hp2
          simp only at hco2
          rw [hco2, coSum_single] at hV2
          split at he
          · rename_i hc2
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at hc2
            obtain ⟨⟨⟨rfl, -⟩, -⟩, h22⟩ := hc2
            rw [hrow2, tabOf_get S p (S.F - p) r2 hr2] at h22
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; subst he
            unfold edgeOK
            have hfam : [c2] ∈ sel.getD r [] := by rw [← hs1]; exact hs
            obtain ⟨A, X, I, J, K, -, hsupp⟩ := (spec r hr).2.1 [c2] hfam
            have hc5 : c2 < 5 := by
              have := ((suppFacts _ (posRow_mem A X I J K)).2 c2).mp (by rw [hsupp]; simp)
              exact this.1
            have hv1 := hpos (c2, v) (by rw [hco]; simp)
            have := ePP C r r2 c2 hc5 val v v2 hV hV2 hv1 (by simpa using h2) h22 _ hfam (spec r hr)
            dsimp only; omega
          · simp at he
        · simp at he
      · simp at he
    · simp at he

end
end P20.Chk
