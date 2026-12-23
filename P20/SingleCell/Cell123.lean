module

public import P20.SingleCell.Glue123
public import P20.Midpoint.Tables

@[expose] public section

/-! The E88 setting: a colour with a single cell `p + a = D_x`, and its support table. -/
namespace P20.Chk
open P20 P20.NS
open Classical

variable (S : NS) {a x i j k : Int}

theorem atomF_atom (fr : S.Frame a x i j k) (c : Nat) (hc : c < 5) : S.Atom (atomF a x i j k c) := by
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact fr.ha
  · exact fr.hx
  · exact fr.hi
  · exact fr.hj
  · exact fr.hk

theorem atomF_cover (fr : S.Frame a x i j k) (b : Int) (hb : S.Atom b) :
    ∃ c, c < 5 ∧ atomF a x i j k c = b := by
  rcases fr.gen b hb with rfl|rfl|rfl|rfl|rfl
  · exact ⟨2, by omega, rfl⟩
  · exact ⟨0, by omega, rfl⟩
  · exact ⟨1, by omega, rfl⟩
  · exact ⟨3, by omega, rfl⟩
  · exact ⟨4, by omega, rfl⟩

theorem atomF_inj (fr : S.Frame a x i j k) (c d : Nat) (hc : c < 5) (hd : d < 5)
    (e : atomF a x i j k c = atomF a x i j k d) : c = d := by
  have nd := fr.nd
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or] at nd
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10, -⟩ := nd
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
  simp only [atomF, List.getD_cons_zero, List.getD_cons_succ] at e <;> first | rfl | (exfalso; omega)

theorem rowExt : ∀ r ∈ allVecs, ∀ R ∈ allVecs, (∀ c, c < 5 → bget r c = bget R c) → r = R := by
  have h : allVecs.all (fun r => allVecs.all (fun R => !idx5.all (fun c => bget r c == bget R c) || r == R)) = true := by
    decide +kernel
  intro r hr R hR e
  rw [List.all_eq_true] at h
  have := h r hr; rw [List.all_eq_true] at this
  have := this R hR
  have he : idx5.all (fun c => bget r c == bget R c) = true := by
    simp only [List.all_eq_true, beq_iff_eq, idx5, List.mem_cons, List.mem_nil_iff, or_false]
    intro c hc; exact e c (by omega)
  simp only [he, Bool.not_true, Bool.false_or, beq_iff_eq] at this
  exact this

theorem cntOne : ∀ R ∈ allVecs, cntT R = 1 → ∀ c d, c < 5 → d < 5 → bget R c = true → bget R d = true → c = d := by
  have h : allVecs.all (fun R => cntT R != 1 || idx5.all (fun c => idx5.all (fun d =>
      !bget R c || !bget R d || c == d))) = true := by decide +kernel
  intro R hR h1 c d hc hd bc bd
  rw [List.all_eq_true] at h
  have := h R hR
  simp only [h1, bne_self_eq_false, Bool.false_or, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq] at this
  rcases this c (by simp [idx5]; omega) d (by simp [idx5]; omega) with (h|h)|h
  · rw [bc] at h; exact absurd h (by decide)
  · rw [bd] at h; exact absurd h (by decide)
  · exact h

/-- The E88 single-cell setting (E88 global §1, E120 §2). -/
structure Cell88 (a x i j k p : Int) : Prop where
  asym : S.AS
  fr : S.Frame a x i j k
  hp : S.P p
  mid : p + p ≠ S.F
  cell : S.Entry p a x
  onlyP : ∀ s y, S.Entry p s y → s = a
  onlyQ : ∀ s y, ¬ S.Entry (S.F - p) s y
  kx : ∀ h, S.Atom h → S.P (p + a - h) → h = a
  no : ∀ y z, S.Atom y → S.Atom z → ¬ S.P (y - z)

/-- Value of row `r`: `p + s` in the P layer, `q + s` in the Q layer. -/
def rv (p q : Int) (a x i j k : Int) (r : Nat) : Int := sideVal p q (decide (5 ≤ r)) + atomF a x i j k (r % 5)

noncomputable def tabOf (a x i j k p q : Int) : Tab :=
  [U5 S a x i j k (p + a), U5 S a x i j k (p + x), U5 S a x i j k (p + i), U5 S a x i j k (p + j),
   U5 S a x i j k (p + k), U5 S a x i j k (q + a), U5 S a x i j k (q + x), U5 S a x i j k (q + i),
   U5 S a x i j k (q + j), U5 S a x i j k (q + k)]

theorem tabOf_get (p q : Int) (r : Nat) (hr : r < 10) :
    (tabOf S a x i j k p q).getD r [] = U5 S a x i j k (rv p q a x i j k r) := by
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

section
variable {S} {p : Int} (C : Cell88 S a x i j k p)
include C

theorem cell_q : S.P (S.F - p) := S.reflect C.asym C.hp

theorem rv_pf (r : Nat) : S.PF (sideVal p (S.F - p) (decide (5 ≤ r))) := by
  unfold sideVal; split
  · exact (cell_q C).1
  · exact C.hp.1

theorem rv_mem (r : Nat) : S.mem (rv p (S.F - p) a x i j k r) ∧ 0 < rv p (S.F - p) a x i j k r := by
  have h := rv_pf C r
  have ha := atomF_atom S C.fr (r % 5) (Nat.mod_lt _ (by omega))
  exact ⟨h.2 _ ha.1 ha.2.1, by have := S.pfPositive h; have := ha.2.1; unfold rv; omega⟩

theorem self_not (r : Nat) : bget (U5 S a x i j k (rv p (S.F - p) a x i j k r)) (r % 5) = false := by
  have hc : r % 5 < 5 := Nat.mod_lt _ (by omega)
  apply Bool.eq_false_iff.mpr; intro h
  rw [bget_U5 S _ _ hc] at h
  exact S.noLoop (rv_pf C r) _ h

omit C in
theorem cnt_of_bget : ∀ R ∈ allVecs, ∀ c, c < 5 → bget R c = true → 1 ≤ cntT R := by
  have h : allVecs.all (fun R => idx5.all (fun c => !bget R c || decide (1 ≤ cntT R))) = true := by
    decide +kernel
  intro R hR c hc hb
  rw [List.all_eq_true] at h
  have := h R hR
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
  rcases this c (by simp [idx5]; omega) with h|h
  · rw [hb] at h; exact absurd h (by decide)
  · exact h

theorem cnt_U5_pos (v : Int) (hv : S.mem v) (hp : 0 < v) : 1 ≤ cntT (U5 S a x i j k v) := by
  obtain ⟨z, hz, u⟩ := S.anyUse hv hp
  obtain ⟨c, hc, rfl⟩ := atomF_cover S C.fr z hz
  exact cnt_of_bget _ (U5_mem S v) c hc ((bget_U5 S v c hc).mpr u)

theorem single_of_cnt (v : Int) (h1 : cntT (U5 S a x i j k v) = 1) (c : Nat) (hc : c < 5)
    (hb : bget (U5 S a x i j k v) c = true) : S.Single v (atomF a x i j k c) := by
  intro b hb' u
  obtain ⟨d, hd, rfl⟩ := atomF_cover S C.fr b hb'
  have := cntOne _ (U5_mem S v) h1 d c hd hc ((bget_U5 S v d hd).mpr u) hb
  rw [this]

theorem row0 : U5 S a x i j k (p + a) = [false, true, false, false, false] := by
  have sx : S.Single (p + a) x := C.cell.2.2
  have ux : S.Uses (p + a) x := S.atSingle C.hp.1 C.fr.ha sx
  apply rowExt _ (U5_mem S _) _ (by decide)
  intro c hc
  have key : bget (U5 S a x i j k (p + a)) c = true ↔ c = 1 := by
    rw [bget_U5 S _ c hc]
    constructor
    · intro u
      have := sx _ (atomF_atom S C.fr c hc) u
      exact atomF_inj S C.fr c 1 hc (by omega) this
    · rintro rfl; exact ux
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 by omega) with rfl|rfl|rfl|rfl|rfl
  · simp only [bget, List.getD_cons_zero]; exact Bool.eq_false_iff.mpr (fun h => by have := key.mp h; omega)
  · simp only [bget, List.getD_cons_zero, List.getD_cons_succ]; exact key.mpr rfl
  · simp only [bget, List.getD_cons_zero, List.getD_cons_succ]; exact Bool.eq_false_iff.mpr (fun h => by have := key.mp h; omega)
  · simp only [bget, List.getD_cons_zero, List.getD_cons_succ]; exact Bool.eq_false_iff.mpr (fun h => by have := key.mp h; omega)
  · simp only [bget, List.getD_cons_zero, List.getD_cons_succ]; exact Bool.eq_false_iff.mpr (fun h => by have := key.mp h; omega)

theorem mixedRow (r : Nat) (hr : r < 10) (h0 : r ≠ 0) :
    2 ≤ cntT (U5 S a x i j k (rv p (S.F - p) a x i j k r)) := by
  obtain ⟨hm, hpos⟩ := rv_mem C r
  have h1 := cnt_U5_pos C _ hm hpos
  apply Classical.byContradiction; intro hn
  have e1 : cntT (U5 S a x i j k (rv p (S.F - p) a x i j k r)) = 1 := by omega
  obtain ⟨c, hc, hb⟩ := cnt_pos _ (U5_mem S _) h1
  have sg := single_of_cnt C _ e1 c hc hb
  have hs := atomF_atom S C.fr (r % 5) (Nat.mod_lt _ (by omega))
  by_cases hl : 5 ≤ r
  · have hq : sideVal p (S.F - p) (decide (5 ≤ r)) = S.F - p := by simp [sideVal, hl]
    unfold rv at sg; rw [hq] at sg
    exact C.onlyQ _ _ ⟨cell_q C, hs, sg⟩
  · have hq : sideVal p (S.F - p) (decide (5 ≤ r)) = p := by simp [sideVal, hl]
    unfold rv at sg; rw [hq] at sg
    have := C.onlyP _ _ ⟨C.hp, hs, sg⟩
    have := atomF_inj S C.fr (r % 5) 0 (Nat.mod_lt _ (by omega)) (by omega) this
    omega

theorem qRowA (r : Nat) (h7 : 7 ≤ r) (h9 : r ≤ 9) :
    bget (U5 S a x i j k (rv p (S.F - p) a x i j k r)) 0 = true := by
  rw [bget_U5 S _ 0 (by omega)]
  simp only [atomF, List.getD_cons_zero]
  have hq : sideVal p (S.F - p) (decide (5 ≤ r)) = S.F - p := by simp [sideVal, show 5 ≤ r by omega]
  unfold rv; rw [hq]
  have hh := atomF_atom S C.fr (r % 5) (Nat.mod_lt _ (by omega))
  generalize hd : atomF a x i j k (r % 5) = h at hh
  have hx : h ≠ x := by
    intro e; rw [← hd] at e
    have := atomF_inj S C.fr (r % 5) 1 (Nat.mod_lt _ (by omega)) (by omega) e; omega
  have ha : h ≠ a := by
    intro e; rw [← hd] at e
    have := atomF_inj S C.fr (r % 5) 0 (Nat.mod_lt _ (by omega)) (by omega) e; omega
  have n1 : ¬ S.mem (p + a - h) := fun m => hx (C.cell.2.2 h hh m)
  apply Classical.byContradiction; intro n2
  unfold Uses at n2
  have pf := C.asym (p + a - h) n1 (by rw [show S.F - (p + a - h) = S.F - p + h - a by omega]; exact n2)
  have ne : p + a - h ≠ S.F := by
    intro e; apply n2; rw [show S.F - p + h - a = 0 by omega]; exact S.zero
  exact ha (C.kx h hh ⟨pf, ne⟩)

omit C in
theorem oppRows (t u : Nat) (ht : t < 5) (hu : u < 5) :
    oppOK (U5 S a x i j k (p + atomF a x i j k t)) (U5 S a x i j k (S.F - p + atomF a x i j k u)) t u = true := by
  unfold oppOK
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff]
  by_cases e : t = u
  · exact .inl e
  · right
    by_cases h1 : bget (U5 S a x i j k (p + atomF a x i j k t)) u = true
    · right
      apply Bool.eq_false_iff.mpr; intro h2
      rw [bget_U5 S _ _ hu] at h1; rw [bget_U5 S _ _ ht] at h2
      unfold Uses at h1 h2
      have := S.add h1 h2
      exact S.gap (by rw [show p + atomF a x i j k t - atomF a x i j k u +
        (S.F - p + atomF a x i j k u - atomF a x i j k t) = S.F by omega] at this; exact this)
    · left; exact Bool.eq_false_iff.mpr h1

omit C in
theorem rowOK_of (r : Nat) (v : Row) (hv : v ∈ allVecs) (hs : bget v (r % 5) = false)
    (h0 : r = 0 → v = [false, true, false, false, false]) (h2 : r ≠ 0 → 2 ≤ cntT v)
    (h7 : 7 ≤ r → r ≤ 9 → bget v 0 = true) : rowOK r v = true := by
  have hl : v.length = 5 := by
    unfold allVecs at hv; simp only [List.mem_flatMap, List.mem_map, List.mem_cons] at hv
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hv; rfl
  unfold rowOK
  simp only [hl, hs, beq_self_eq_true, Bool.not_false, Bool.true_and, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · by_cases e : r = 0
    · subst e; simp [h0 rfl]
    · have : (r == 0) = false := by simp [e]
      rw [this]; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]; exact h2 e
  · by_cases e : r = 7 ∨ r = 8 ∨ r = 9
    · have := h7 (by omega) (by omega)
      rcases e with rfl|rfl|rfl <;> simp [this]
    · have : (r == 7 || r == 8 || r == 9) = false := by simp; omega
      rw [this]; rfl

theorem rowOK_rv (r : Nat) (hr : r < 10) :
    rowOK r (U5 S a x i j k (rv p (S.F - p) a x i j k r)) = true := by
  apply rowOK_of r _ (U5_mem S _) (self_not C r)
  · rintro rfl; exact row0 C
  · exact mixedRow C r hr
  · exact qRowA C r

theorem tabIn : tabOf S a x i j k p (S.F - p) ∈ genAll := by
  apply genAll_mem
  · exact rowOK_rv C 0 (by omega)
  · exact rowOK_rv C 1 (by omega)
  · exact rowOK_rv C 2 (by omega)
  · exact rowOK_rv C 3 (by omega)
  · exact rowOK_rv C 4 (by omega)
  · exact rowOK_rv C 5 (by omega)
  · exact rowOK_rv C 6 (by omega)
  · exact rowOK_rv C 7 (by omega)
  · exact rowOK_rv C 8 (by omega)
  · exact rowOK_rv C 9 (by omega)
  · intro t u ht hu
    have := oppRows (S := S) (a := a) (x := x) (i := i) (j := j) (k := k) (p := p) t u ht hu
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    exact this

end
end P20.Chk
