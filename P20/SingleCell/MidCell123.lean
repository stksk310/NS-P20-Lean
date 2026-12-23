module

public import P20.SingleCell.Perm123

@[expose] public section

/-!
# E123A MidCell123: E88 midpoint single cell (`E88/proofs/leaf.md`, single six tables)

A midpoint colour `p = F/2` appearing in exactly one cell `p + a = D_x` (column `x`, input `a` only).
Its support table is one of the six single tables of `leaf.md` (up to renaming `i, j, k`), and a
realised word selection is one of the 121 selections `M121` used by E89 mid.
Only the standard axioms are used.
-/
namespace P20.Chk
open P20 P20.NS

/-! ## Finite part -/

def rowOKM (r : Nat) (v : Row) : Bool :=
  v.length == 5 && !bget v r &&
  (if r == 0 then v == [false, true, false, false, false] else decide (2 ≤ cntT v)) &&
  (if r == 2 || r == 3 || r == 4 then bget v 0 else true)

def candM (r : Nat) : List Row := allVecs.filter (rowOKM r)

def oppM (T : Tab) : Bool :=
  idx5.all fun t => idx5.all fun u => t == u || !(bget (T.getD t []) u && bget (T.getD u []) t)

def genM : List Tab :=
  ((candM 0).flatMap fun r0 => (candM 1).flatMap fun r1 => (candM 2).flatMap fun r2 =>
    (candM 3).flatMap fun r3 => (candM 4).map fun r4 => [r0, r1, r2, r3, r4]).filter oppM

/-- The six single tables of `leaf.md`, in its order (atoms `a x i j k`). -/
def midTabs : List Tab := [
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, true, false], [true, false, false, false, true], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, true, false], [true, false, false, false, true], [true, false, true, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, true, false], [true, false, false, false, true], [true, true, true, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [true, false, false, false, true], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, true, true], [true, false, false, false, true], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, true], [true, false, false, true, false], [true, false, false, false, true], [true, false, true, false, false]]]

def permTab5 (π : List Nat) (T : Tab) : Tab := π.map fun t => permRow π (T.getD t [])

def goodM (T : Tab) : Bool := perms.any fun π => midTabs.contains (permTab5 π T)

theorem genM_good : genM.all goodM = true := by decide +kernel

theorem midTabs_le3 : midTabs.all (fun T => T.all fun v => decide (cntT v ≤ 3)) = true := by decide

def validM (sel : List (List (List Nat))) : Bool :=
  idx5.all fun r1 => idx5.all fun r2 =>
    r1 == r2 || !isDP (sel.getD r1 []) || !isDP (sel.getD r2 []) ||
      !(letters (sel.getD r1 [])).any (fun y => (letters (sel.getD r2 [])).contains y)

/-- The 121 midpoint selections (table index in `leaf.md` order, word families per row). -/
def M121 : List (Nat × List (List (List Nat))) :=
  [0, 1, 2, 3, 4, 5].flatMap fun t => ((selsOf (midTabs.getD t [])).filter validM).map fun s => (t, s)

theorem M121_length : M121.length = 121 := by decide +kernel

/-! ## The midpoint single cell -/

variable (S : NS) {a x i j k : Int}

structure MidCell (a x i j k p : Int) : Prop where
  asym : S.AS
  fr : S.Frame a x i j k
  hp : S.P p
  mid : p + p = S.F
  cell : S.Entry p a x
  onlyP : ∀ s y, S.Entry p s y → s = a
  kx : ∀ h, S.Atom h → S.P (p + a - h) → h = a
  no : ∀ y z, S.Atom y → S.Atom z → ¬ S.P (y - z)

noncomputable def tab5 (a x i j k p : Int) : Tab :=
  [U5 S a x i j k (p + a), U5 S a x i j k (p + x), U5 S a x i j k (p + i), U5 S a x i j k (p + j),
   U5 S a x i j k (p + k)]

theorem tab5_get (p : Int) (r : Nat) (hr : r < 5) :
    (tab5 S a x i j k p).getD r [] = U5 S a x i j k (p + atomF a x i j k r) := by
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;> rfl

section
variable {S} {p : Int} (C : MidCell S a x i j k p)
include C

theorem midRowMem (r : Nat) (hr : r < 5) :
    S.mem (p + atomF a x i j k r) ∧ 0 < p + atomF a x i j k r := by
  have ha := atomF_atom S C.fr r hr
  exact ⟨C.hp.1.2 _ ha.1 ha.2.1, by have := S.pfPositive C.hp.1; have := ha.2.1; omega⟩

theorem midCntPos (v : Int) (hv : S.mem v) (hp : 0 < v) : 1 ≤ cntT (U5 S a x i j k v) := by
  obtain ⟨z, hz, u⟩ := S.anyUse hv hp
  obtain ⟨c, hc, rfl⟩ := atomF_cover S C.fr z hz
  exact cnt_of_bget _ (U5_mem S v) c hc ((bget_U5 S v c hc).mpr u)

theorem midSingle (v : Int) (h1 : cntT (U5 S a x i j k v) = 1) (c : Nat) (hc : c < 5)
    (hb : bget (U5 S a x i j k v) c = true) : S.Single v (atomF a x i j k c) := by
  intro b hb' u
  obtain ⟨d, hd, rfl⟩ := atomF_cover S C.fr b hb'
  have := cntOne _ (U5_mem S v) h1 d c hd hc ((bget_U5 S v d hd).mpr u) hb
  rw [this]

theorem midRow0 : U5 S a x i j k (p + a) = [false, true, false, false, false] := by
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

theorem midRowOK (r : Nat) (hr : r < 5) : rowOKM r (U5 S a x i j k (p + atomF a x i j k r)) = true := by
  have fr := C.fr
  have hv := U5_mem S (a := a) (x := x) (i := i) (j := j) (k := k) (p + atomF a x i j k r)
  have hl : (U5 S a x i j k (p + atomF a x i j k r)).length = 5 := by simp [U5]
  have hs : bget (U5 S a x i j k (p + atomF a x i j k r)) r = false := by
    apply Bool.eq_false_iff.mpr; intro h
    rw [bget_U5 S _ _ hr] at h
    exact S.noLoop C.hp.1 _ h
  have h2 : r ≠ 0 → 2 ≤ cntT (U5 S a x i j k (p + atomF a x i j k r)) := by
    intro h0
    obtain ⟨hm, hpos⟩ := midRowMem C r hr
    have h1 := midCntPos C _ hm hpos
    apply Classical.byContradiction; intro hn
    have e1 : cntT (U5 S a x i j k (p + atomF a x i j k r)) = 1 := by omega
    obtain ⟨c, hc, hb⟩ := cnt_pos _ (U5_mem S _) h1
    have sg := midSingle C _ e1 c hc hb
    have hs' := atomF_atom S fr r hr
    have := C.onlyP _ _ ⟨C.hp, hs', sg⟩
    have := atomF_inj S fr r 0 hr (by omega) this
    omega
  have h7 : 2 ≤ r → bget (U5 S a x i j k (p + atomF a x i j k r)) 0 = true := by
    intro h2r
    rw [bget_U5 S _ 0 (by omega)]
    have hh := atomF_atom S fr r hr
    generalize hd : atomF a x i j k r = h at hh ⊢
    simp only [atomF, List.getD_cons_zero]
    have hx : h ≠ x := by
      intro e; rw [← hd] at e
      have := atomF_inj S fr r 1 hr (by omega) e; omega
    have ha : h ≠ a := by
      intro e; rw [← hd] at e
      have := atomF_inj S fr r 0 hr (by omega) e; omega
    have n1 : ¬ S.mem (p + a - h) := fun m => hx (C.cell.2.2 h hh m)
    apply Classical.byContradiction; intro n2
    unfold Uses at n2
    have pf := C.asym (p + a - h) n1 (by rw [show S.F - (p + a - h) = p + h - a by have := C.mid; omega]; exact n2)
    have ne : p + a - h ≠ S.F := by
      intro e; apply n2; rw [show p + h - a = 0 by have := C.mid; omega]; exact S.zero
    exact ha (C.kx h hh ⟨pf, ne⟩)
  unfold rowOKM
  simp only [hl, hs, beq_self_eq_true, Bool.not_false, Bool.true_and, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · by_cases e : r = 0
    · subst e; simp only [atomF, List.getD_cons_zero, beq_self_eq_true, ↓reduceIte]
      rw [midRow0 C]; rfl
    · have : (r == 0) = false := by simp [e]
      rw [this]; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]; exact h2 e
  · by_cases e : r = 2 ∨ r = 3 ∨ r = 4
    · have := h7 (by omega)
      rcases e with rfl|rfl|rfl <;> simp [this]
    · have : (r == 2 || r == 3 || r == 4) = false := by simp; omega
      rw [this]; rfl

theorem midOpp (t u : Nat) (ht : t < 5) (hu : u < 5) :
    (t == u || !(bget (U5 S a x i j k (p + atomF a x i j k t)) u &&
      bget (U5 S a x i j k (p + atomF a x i j k u)) t)) = true := by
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
        (p + atomF a x i j k u - atomF a x i j k t) = S.F by have := C.mid; omega] at this; exact this)
    · left; exact Bool.eq_false_iff.mpr h1

theorem midIn : tab5 S a x i j k p ∈ genM := by
  unfold genM
  rw [List.mem_filter]
  refine ⟨?_, ?_⟩
  · simp only [List.mem_flatMap, List.mem_map]
    exact ⟨_, List.mem_filter.mpr ⟨U5_mem S _, midRowOK C 0 (by omega)⟩,
      _, List.mem_filter.mpr ⟨U5_mem S _, midRowOK C 1 (by omega)⟩,
      _, List.mem_filter.mpr ⟨U5_mem S _, midRowOK C 2 (by omega)⟩,
      _, List.mem_filter.mpr ⟨U5_mem S _, midRowOK C 3 (by omega)⟩,
      _, List.mem_filter.mpr ⟨U5_mem S _, midRowOK C 4 (by omega)⟩, rfl⟩
  · unfold oppM
    rw [List.all_eq_true]; intro t ht; rw [List.all_eq_true]; intro u hu
    have ht' : t < 5 := by simp [idx5] at ht; omega
    have hu' : u < 5 := by simp [idx5] at hu; omega
    rw [tab5_get S p t ht', tab5_get S p u hu']
    exact midOpp C t u ht' hu'

theorem permMid (n : Nat) (hn : n < 6) :
    ∃ i' j' k', MidCell S a x i' j' k' p ∧
      tab5 S a x i' j' k' p = permTab5 (perms.getD n []) (tab5 S a x i j k p) := by
  have mk : ∀ {i' j' k'}, S.Frame a x i' j' k' → MidCell S a x i' j' k' p := fun fr =>
    ⟨C.asym, fr, C.hp, C.mid, C.cell, C.onlyP, C.kx, C.no⟩
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨i, j, k, C, rfl⟩
  · exact ⟨i, k, j, mk (S.swapJK C.fr), rfl⟩
  · exact ⟨j, i, k, mk (S.swapIJ C.fr), rfl⟩
  · exact ⟨j, k, i, mk (S.swapJK (S.swapIJ C.fr)), rfl⟩
  · exact ⟨k, i, j, mk (S.swapIJ (S.swapJK C.fr)), rfl⟩
  · exact ⟨k, j, i, mk (S.swapIJ (S.swapJK (S.swapIJ C.fr))), rfl⟩

/-- **The six single tables** (E88 `leaf.md`): after renaming `i, j, k`, the support table of a
    midpoint single cell is one of `midTabs`. -/
theorem midTab :
    ∃ i' j' k' t, MidCell S a x i' j' k' p ∧ t < 6 ∧ tab5 S a x i' j' k' p = midTabs.getD t [] := by
  have g := List.all_eq_true.mp genM_good _ (midIn C)
  unfold goodM at g
  rw [List.any_eq_true] at g
  obtain ⟨π, hπ, hc⟩ := g
  obtain ⟨n, hn, rfl⟩ : ∃ n, n < 6 ∧ perms.getD n [] = π := by
    simp only [perms, List.mem_cons, List.mem_nil_iff, or_false] at hπ
    rcases hπ with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩
    · exact ⟨4, by omega, rfl⟩
    · exact ⟨5, by omega, rfl⟩
  obtain ⟨i', j', k', C', ht⟩ := permMid C n hn
  rw [List.contains_iff_mem, List.mem_iff_getElem] at hc
  obtain ⟨t, htl, hteq⟩ := hc
  have tl : t < 6 := by simpa [midTabs] using htl
  refine ⟨i', j', k', t, C', tl, ?_⟩
  rw [ht, ← hteq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htl]; rfl

/-! ## Word selection -/

/-- **x rule** for the midpoint cell (same proof as `xRule`). -/
theorem xRuleM (v : Int) (h2 : cntT (U5 S a x i j k v) = 2) (hx1 : bget (U5 S a x i j k v) 1 = true) :
    RealW a x i j k v (supp (U5 S a x i j k v)) := by
  have fr := C.fr
  apply Classical.byContradiction; intro nfull
  have nf : ∀ A X I J K, v = word5 a x i j k A X I J K → posRow A X I J K ≠ U5 S a x i j k v :=
    fun A X I J K e hp => nfull ⟨A, X, I, J, K, e, by rw [hp]⟩
  obtain ⟨w, hw5, hw1, hR⟩ := cntTwo _ (U5_mem S v) h2 1 (by omega) hx1
  have sub : ∀ A X I J K, v = word5 a x i j k A X I J K → ∀ e, e < 5 →
      bget (posRow A X I J K) e = true → e = 1 ∨ e = w :=
    fun A X I J K ev e he hb => (hR e he).mp (usesOfWord S fr ev e he hb)
  have notboth : ∀ A X I J K, v = word5 a x i j k A X I J K → bget (posRow A X I J K) 1 = true →
      bget (posRow A X I J K) w = true → False := by
    intro A X I J K ev b1 bw
    apply nf A X I J K ev
    apply rowExt _ (posRow_mem _ _ _ _ _) _ (U5_mem S _)
    intro e he
    cases hy : bget (U5 S a x i j k v) e
    · cases hx : bget (posRow A X I J K) e
      · rfl
      · exact absurd (usesOfWord S fr ev e he hx) (by rw [hy]; decide)
    · rcases (hR e he).mp hy with rfl|rfl
      · exact b1
      · exact bw
  -- the pure words
  have pureOf : ∀ c, c < 5 → (c = 1 ∨ c = w) → bget (U5 S a x i j k v) c = true →
      ∃ m : Nat, 0 < m ∧ v = (m : Int) * atomF a x i j k c := by
    intro c hc hcw hb
    obtain ⟨A, X, I, J, K, ev, bc⟩ := exWord S fr c hc ((bget_U5 S v c hc).mp hb)
    have only : ∀ d, d < 5 → bget (posRow A X I J K) d = true → d = c := by
      intro d hd bd
      rcases sub A X I J K ev d hd bd with rfl|rfl <;> rcases hcw with rfl|rfl
      · rfl
      · exact (notboth A X I J K ev bd bc).elim
      · exact (notboth A X I J K ev bc bd).elim
      · rfl
    refine ⟨[A, X, I, J, K].getD c 0, ?_, pureBits ev c hc only⟩
    exact (bget_posRow _ _ _ _ _ c hc).mp bc
  obtain ⟨m, hm0, hm⟩ := pureOf 1 (by omega) (.inl rfl) hx1
  obtain ⟨n, hn0, hn⟩ := pureOf w hw5 (.inr rfl) ((hR w hw5).mpr (.inr rfl))
  have hwA := atomF_atom S fr w hw5
  have wx : atomF a x i j k w ≠ x := fun e => hw1 (atomF_inj S fr w 1 hw5 (by omega) e)
  obtain ⟨N, hcrit, hN⟩ := (S.entryIff fr.hx).mp C.cell |>.2.2
  -- `m x` has a word avoiding `x`
  obtain ⟨wl, hwl, hall⟩ := S.repeatWord _ n hwA
  have hZ : S.Z (mult x m) wl := by
    refine ⟨hwl.1, ?_⟩; rw [hwl.2, multValue, multValue]
    simp only [atomF, List.getD_cons_succ, List.getD_cons_zero] at hm; rw [← hm, hn]
  have xnot : x ∉ wl := fun hm' => wx (hall x hm').symm
  have le := S.cancel hcrit hm0 hZ xnot
  have vx : v = mult x m := by rw [multValue]; simpa [atomF] using hm
  rcases Nat.lt_or_eq_of_le le with lt|eq
  · -- a mixed word from the critical word of `x`
    obtain ⟨-, w0, hz0, hx0⟩ := hcrit.1
    have pos0 : 0 < mult x (N + 1) := posMult fr.hx.2.1 (by omega)
    cases w0 with
    | nil => have : (0 : Int) = mult x (N + 1) := hz0.2; omega
    | cons b rest =>
      have hb : S.Atom b := hz0.1 b (by simp)
      have ub : S.Uses (mult x (N + 1)) b := (S.fullSupport hb).mpr ⟨_, hz0, by simp⟩
      have split := mult_split x (N + 1) (m - (N + 1))
      rw [show N + 1 + (m - (N + 1)) = m by omega] at split
      have hmid : S.mem (v - mult x (N + 1)) := by
        rw [vx, show mult x m - mult x (N + 1) = mult x (m - (N + 1)) by omega]
        exact S.mult_mem fr.hx.1 _
      have ubv : S.Uses v b := S.usesMore ub hmid
      obtain ⟨e, he, rfl⟩ := atomF_cover S fr b hb
      have hbe := (bget_U5 S v e he).mpr ubv
      have ew : e = w := by
        rcases (hR e he).mp hbe with rfl|rfl
        · exact absurd (by simp : atomF a x i j k 1 ∈ atomF a x i j k 1 :: rest) (by simpa [atomF] using hx0)
        · rfl
      subst ew
      obtain ⟨A, X, I, J, K, e0⟩ := S.factor5 fr ub
      obtain ⟨A1, X1, I1, J1, K1, e1, b1, -⟩ := addWord (a := a) (x := x) (i := i) (j := j) (k := k)
        A X I J K e he 1
      obtain ⟨A2, X2, I2, J2, K2, e2, b2, k2⟩ := addWord (a := a) (x := x) (i := i) (j := j) (k := k)
        A1 X1 I1 J1 K1 1 (by omega) (m - (N + 1))
      have ev : v = word5 a x i j k A2 X2 I2 J2 K2 := by
        rw [e2, e1, ← e0]
        have : v - mult x (N + 1) = ((m - (N + 1) : Nat) : Int) * x := by
          rw [vx, ← multValue]; omega
        simp only [atomF, List.getD_cons_succ, List.getD_cons_zero] at this ⊢
        omega
      have be1 : bget (posRow A1 X1 I1 J1 K1) e = true := b1 (by omega)
      exact notboth A2 X2 I2 J2 K2 ev (b2 (by omega)) (k2 e he be1)
  · -- `v = p + a + x`, hence the other letter is `a` and `p + x` is a second cell
    subst eq
    have vv : v = p + a + x := by rw [vx, nextMult, ← hN]
    have ua : S.Uses v a := by
      unfold Uses; rw [show v - a = p + x by omega]; exact C.hp.1.2 x fr.hx.1 fr.hx.2.1
    have w0 : w = 0 := by
      rcases (hR 0 (by omega)).mp ((bget_U5 S v 0 (by omega)).mpr ua) with h|h <;> omega
    subst w0
    have sg : S.Single (p + x) a := by
      intro b hb u
      have ubv : S.Uses v b := S.usesMore u (by rw [show v - (p + x) = a by omega]; exact fr.ha.1)
      obtain ⟨e, he, rfl⟩ := atomF_cover S fr b hb
      rcases (hR e he).mp ((bget_U5 S v e he).mpr ubv) with rfl|rfl
      · exact absurd u (S.noLoop C.hp.1 x)
      · rfl
    have := C.onlyP x a ⟨C.hp, fr.hx, sg⟩
    exact absurd (atomF_inj S fr 1 0 (by omega) (by omega) this) (by omega)

omit C in
theorem rowWordOfM (r : Nat) (hr : r < 5) (sw : List Nat) (h : RealW a x i j k (p + atomF a x i j k r) sw) :
    ∃ cs, RowWord (atomF a x i j k) p p r sw cs := by
  obtain ⟨A, X, I, J, K, e, hs⟩ := h
  obtain ⟨hl, hp, hsum⟩ := wordSum a x i j k A X I J K
  rw [hs] at hl hp hsum
  refine ⟨coefs A X I J K sw, hl, hp, ?_⟩
  rw [← hsum, ← e]
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem row0CoefM (sw : List Nat) (hs : sw ∈ [[1]])
    (h : RealW a x i j k (p + a) sw) : ∃ cs', RowWord (atomF a x i j k) p p 0 sw cs' ∧
      ∀ c ∈ cs', 2 ≤ c := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs; subst hs
  obtain ⟨A, X, I, J, K, e, hsupp⟩ := h
  obtain ⟨hl, hp, hsum⟩ := wordSum a x i j k A X I J K
  rw [hsupp] at hl hp hsum
  refine ⟨coefs A X I J K [1], ⟨hl, hp, ?_⟩, ?_⟩
  · rw [← hsum, ← e]; rfl
  · intro c hc
    simp only [coefs, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero,
      List.mem_cons, List.mem_nil_iff, or_false] at hc
    subst hc
    have h1 := hp (X : Int) (by simp [coefs])
    try simp only [coefs, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero] at h1
    apply Classical.byContradiction; intro hlt
    have X1 : X = 1 := by omega
    have only : ∀ d, d < 5 → bget (posRow A X I J K) d = true → d = 1 := by
      intro d hd hb
      have := (suppFacts _ (posRow_mem A X I J K)).2 d
      rw [hsupp] at this
      simpa using this.mpr ⟨hd, hb⟩
    have ev := pureBits e 1 (by omega) only
    simp only [List.getD_cons_succ, List.getD_cons_zero, X1, atomF] at ev
    apply C.no x a C.fr.hx C.fr.ha
    rw [show x - a = p by omega]; exact C.hp

theorem midSel (h3 : ∀ r, r < 5 → cntT (U5 S a x i j k (p + atomF a x i j k r)) ≤ 3) :
    ∃ sel, sel ∈ selsOf (tab5 S a x i j k p) ∧ validM sel = true ∧
      ∀ r sw, sw ∈ sel.getD r [] → ∃ cs, RowWord (atomF a x i j k) p p r sw cs ∧
        (r = 0 → ∀ c ∈ cs, 2 ≤ c) := by
  have spec : ∀ r, r < 5 → ∃ f, RowSpec S a x i j k (p + atomF a x i j k r) f := by
    intro r hr
    obtain ⟨hm, hpos⟩ := midRowMem C r hr
    exact rowFamily S C.fr _ (midCntPos C _ hm hpos) (h3 r hr) (xRuleM C _)
  let F : Nat → List (List Nat) := fun r => if h : r < 5 then Classical.choose (spec r h) else []
  have hF : ∀ r (h : r < 5), RowSpec S a x i j k (p + atomF a x i j k r) (F r) := by
    intro r h; simp only [F, dif_pos h]; exact Classical.choose_spec (spec r h)
  let sel := [F 0, F 1, F 2, F 3, F 4]
  have gd : ∀ r, sel.getD r [] = F r := by
    intro r
    by_cases hr : r < 5
    · rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;> rfl
    · have : F r = [] := by simp only [F, dif_neg hr]
      rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [sel]; omega)]; rfl
  refine ⟨sel, ?_, ?_, ?_⟩
  · apply prod_mem
    · simp [sel, tab5]
    · intro r hr
      have hr' : r < 5 := by simpa [tab5] using hr
      rw [gd r]
      have := (hF r hr').1
      rw [← tab5_get S p r hr'] at this
      have e : ((tab5 S a x i j k p).map fun v => options (supp v)).getD r [] =
          options (supp ((tab5 S a x i j k p).getD r [])) := by
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;> rfl
      rw [e]; exact this
  · unfold validM
    rw [List.all_eq_true]; intro r1 m1; rw [List.all_eq_true]; intro r2 m2
    have l1 : r1 < 5 := by simp [idx5] at m1; omega
    have l2 : r2 < 5 := by simp [idx5] at m2; omega
    rw [gd, gd]
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true']
    by_cases e : r1 = r2
    · exact .inl (.inl (.inl e))
    by_cases d1 : isDP (F r1) = true
    · by_cases d2 : isDP (F r2) = true
      · by_cases sh : (letters (F r1)).any (fun y => (letters (F r2)).contains y) = true
        · exfalso
          obtain ⟨ev, -⟩ := dpSame S C.fr _ _ _ _ (hF r1 l1) (hF r2 l2) d1 d2 sh
          exact e (atomF_inj S C.fr r1 r2 l1 l2 (by omega))
        · exact .inr (by simpa using sh)
      · exact .inl (.inr (by simpa using d2))
    · exact .inl (.inl (.inr (by simpa using d1)))
  · intro r sw hs
    rw [gd] at hs
    by_cases hr : r < 5
    · have rw' := (hF r hr).2.1 sw hs
      by_cases r0 : r = 0
      · subst r0
        have hf := (hF 0 hr).1
        have e0 : U5 S a x i j k (p + atomF a x i j k 0) = [false, true, false, false, false] :=
          midRow0 C
        rw [e0] at hf
        have hm : F 0 = [[1]] := by simpa [supp, suppFrom, options] using hf
        rw [hm] at hs
        obtain ⟨cs, h1, h2⟩ := row0CoefM C sw hs rw'
        exact ⟨cs, h1, fun _ => h2⟩
      · obtain ⟨cs, h1⟩ := rowWordOfM (p := p) r hr sw rw'
        exact ⟨cs, h1, fun h => absurd h r0⟩
    · simp only [F, dif_neg hr] at hs; simp at hs

end

/-- **E88 midpoint, single six tables**: a midpoint single cell has, after renaming `i, j, k`,
    one of the six tables and a realised selection among the 121 selections `M121`. -/
theorem e88mid {S : NS} {a x i j k p : Int} (C : MidCell S a x i j k p) :
    ∃ i' j' k' t sel, MidCell S a x i' j' k' p ∧ t < 6 ∧ tab5 S a x i' j' k' p = midTabs.getD t [] ∧
      (t, sel) ∈ M121 ∧
      ∀ r sw, sw ∈ sel.getD r [] → ∃ cs, RowWord (atomF a x i' j' k') p p r sw cs ∧
        (r = 0 → ∀ c ∈ cs, 2 ≤ c) := by
  obtain ⟨i', j', k', t, C', tl, tg⟩ := midTab C
  have h3 : ∀ r, r < 5 → cntT (U5 S a x i' j' k' (p + atomF a x i' j' k' r)) ≤ 3 := by
    intro r hr
    rw [← tab5_get S p r hr, tg]
    have := midTabs_le3
    rw [List.all_eq_true] at this
    have := this (midTabs.getD t []) (getD_mem [] midTabs t (by simp [midTabs]; omega))
    rw [List.all_eq_true] at this
    have hl : r < (midTabs.getD t []).length := by
      rw [← tg]; simp [tab5]; omega
    have := this ((midTabs.getD t []).getD r []) (getD_mem [] _ r hl)
    simpa using this
  obtain ⟨sel, hs, hv, hr⟩ := midSel C' h3
  refine ⟨i', j', k', t, sel, C', tl, tg, ?_, hr⟩
  unfold M121
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq]
  refine ⟨t, by simp; omega, sel, ⟨by rw [← tg]; exact hs, hv⟩, rfl, rfl⟩

end P20.Chk
