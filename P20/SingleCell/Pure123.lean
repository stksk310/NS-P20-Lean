module

public import P20.SingleCell.Cell123

@[expose] public section

/-! Double-pure rows (E88 §1): rows sharing a letter have the same value; no double-pure row uses `x`. -/
namespace P20.Chk
open P20 P20.NS
open Classical

variable (S : NS) {a x i j k : Int}

theorem pureVal (v : Int) (c : Nat) (h : RealW a x i j k v [c]) :
    ∃ m : Nat, 1 ≤ m ∧ v = (m : Int) * atomF a x i j k c := by
  obtain ⟨A, X, I, J, K, e, hs⟩ := h
  obtain ⟨-, hpos, hsum⟩ := wordSum a x i j k A X I J K
  rw [hs] at hpos hsum
  simp only [coefs, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
    List.sum_cons, List.sum_nil, List.mem_cons, List.mem_nil_iff, or_false, forall_eq] at hpos hsum
  refine ⟨[A, X, I, J, K].getD c 0, by omega, ?_⟩
  rw [e, hsum]; omega

theorem word2 (c d : Nat) (hc : c < 5) (hd : d < 5) (ne : c ≠ d) (m n : Nat) :
    ∃ A X I J K, word5 a x i j k A X I J K = (m : Int) * atomF a x i j k c + (n : Int) * atomF a x i j k d ∧
      ∀ e, e < 5 → (bget (posRow A X I J K) e = true ↔ (e = c ∧ 0 < m) ∨ (e = d ∧ 0 < n)) := by
  let f : Nat → Nat := fun e => if e = c then m else if e = d then n else 0
  refine ⟨f 0, f 1, f 2, f 3, f 4, ?_, ?_⟩
  · simp only [word5, multValue, f]
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    simp [atomF] at ne ⊢ <;> omega
  · intro e he
    rw [bget_posRow _ _ _ _ _ e he]
    have key : [f 0, f 1, f 2, f 3, f 4].getD e 0 = f e := by
      rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;> rfl
    rw [key]; simp only [f]
    have ne2 : d ≠ c := Ne.symm ne
    by_cases h1 : e = c <;> by_cases h2 : e = d <;> simp [h1, h2, ne, ne2] <;> omega

theorem usesOfWord (fr : S.Frame a x i j k) {v : Int} {A X I J K : Nat}
    (e : v = word5 a x i j k A X I J K) (c : Nat) (hc : c < 5) (hb : bget (posRow A X I J K) c = true) :
    bget (U5 S a x i j k v) c = true := by
  have hs := wordSub S fr e
  simp only [subRow, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hs
  rcases hs c (by simp [idx5]; omega) with h|h
  · rw [hb] at h; exact absurd h (by decide)
  · exact h

theorem dpLt (fr : S.Frame a x i j k) (v v' : Int) (c d d' : Nat) (hc : c < 5) (hd : d < 5) (hd' : d' < 5)
    (ne : c ≠ d) (m n m' : Nat) (hn : 1 ≤ n) (hm : v = (m : Int) * atomF a x i j k c)
    (hn' : v = (n : Int) * atomF a x i j k d) (hm' : v' = (m' : Int) * atomF a x i j k c)
    (sv' : ∀ e, e < 5 → (bget (U5 S a x i j k v') e = true ↔ e = c ∨ e = d'))
    (nf' : ∀ A X I J K, v' = word5 a x i j k A X I J K → posRow A X I J K ≠ U5 S a x i j k v')
    (lt : m < m') : False := by
  obtain ⟨A, X, I, J, K, ew, hb⟩ := word2 (a := a) (x := x) (i := i) (j := j) (k := k) c d hc hd ne (m' - m) n
  have ev : v' = word5 a x i j k A X I J K := by
    rw [ew, hm', show ((m' - m : Nat) : Int) = (m' : Int) - (m : Int) by omega, Int.sub_mul]
    omega
  have bd : bget (U5 S a x i j k v') d = true := usesOfWord S fr ev d hd ((hb d hd).mpr (.inr ⟨rfl, hn⟩))
  have hdd : d = d' := by
    rcases (sv' d hd).mp bd with h|h
    · exact absurd h.symm ne
    · exact h
  subst hdd
  apply nf' A X I J K ev
  apply rowExt _ (posRow_mem _ _ _ _ _) _ (U5_mem S _)
  intro e he
  have h1 := hb e he
  have h2 := sv' e he
  cases hx : bget (posRow A X I J K) e <;> cases hy : bget (U5 S a x i j k v') e <;>
    simp only [hx, hy, Bool.false_eq_true, false_iff, true_iff, iff_true, iff_false, not_or] at h1 h2 ⊢ <;> omega

theorem dpEq (fr : S.Frame a x i j k) (v v' : Int) (c d d' : Nat) (hc : c < 5) (hd : d < 5) (hd' : d' < 5)
    (ne : c ≠ d) (ne' : c ≠ d')
    (h1 : RealW a x i j k v [c]) (h2 : RealW a x i j k v [d])
    (h1' : RealW a x i j k v' [c]) (h2' : RealW a x i j k v' [d'])
    (sv : ∀ e, e < 5 → (bget (U5 S a x i j k v) e = true ↔ e = c ∨ e = d))
    (sv' : ∀ e, e < 5 → (bget (U5 S a x i j k v') e = true ↔ e = c ∨ e = d'))
    (nf : ∀ A X I J K, v = word5 a x i j k A X I J K → posRow A X I J K ≠ U5 S a x i j k v)
    (nf' : ∀ A X I J K, v' = word5 a x i j k A X I J K → posRow A X I J K ≠ U5 S a x i j k v') :
    v = v' := by
  obtain ⟨m, -, hm⟩ := pureVal v c h1
  obtain ⟨n, hn, hn2⟩ := pureVal v d h2
  obtain ⟨m', -, hm'⟩ := pureVal v' c h1'
  obtain ⟨n', hn', hn2'⟩ := pureVal v' d' h2'
  rcases Nat.lt_trichotomy m m' with lt|eq|gt
  · exact (dpLt S fr v v' c d d' hc hd hd' ne m n m' hn hm hn2 hm' sv' nf' lt).elim
  · rw [hm, hm', eq]
  · exact (dpLt S fr v' v c d' d hc hd' hd ne' m' n' m hn' hm' hn2' hm sv nf gt).elim

theorem cntTwo : ∀ R ∈ allVecs, cntT R = 2 → ∀ c, c < 5 → bget R c = true →
    ∃ w, w < 5 ∧ w ≠ c ∧ ∀ e, e < 5 → (bget R e = true ↔ e = c ∨ e = w) := by
  have h : allVecs.all (fun R => cntT R != 2 || idx5.all (fun c => !bget R c ||
      idx5.any (fun w => w != c && idx5.all (fun e => bget R e == (e == c || e == w))))) = true := by
    decide +kernel
  intro R hR h2 c hc hb
  rw [List.all_eq_true] at h
  have := h R hR
  simp only [h2, bne_self_eq_false, Bool.false_or, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
  rcases this c (by simp [idx5]; omega) with h|⟨w, hw, hne, hall⟩
  · rw [hb] at h; exact absurd h (by decide)
  · refine ⟨w, by simp [idx5] at hw; omega, hne, fun e he => ?_⟩
    have := hall e (by simp [idx5]; omega)
    rw [this]; simp

theorem addWord (A X I J K : Nat) (c : Nat) (hc : c < 5) (n : Nat) :
    ∃ A' X' I' J' K', word5 a x i j k A' X' I' J' K' = word5 a x i j k A X I J K + (n : Int) * atomF a x i j k c ∧
      (0 < n → bget (posRow A' X' I' J' K') c = true) ∧
      (∀ e, e < 5 → bget (posRow A X I J K) e = true → bget (posRow A' X' I' J' K') e = true) := by
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 by omega) with rfl|rfl|rfl|rfl|rfl
  · refine ⟨A + n, X, I, J, K, by simp [word5, multValue, atomF, Int.add_mul]; omega, fun h => by simp [posRow, bget]; omega, ?_⟩
    intro e he hb; rw [bget_posRow _ _ _ _ _ e he] at hb ⊢
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;> simp at hb ⊢ <;> omega
  · refine ⟨A, X + n, I, J, K, by simp [word5, multValue, atomF, Int.add_mul]; omega, fun h => by simp [posRow, bget]; omega, ?_⟩
    intro e he hb; rw [bget_posRow _ _ _ _ _ e he] at hb ⊢
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;> simp at hb ⊢ <;> omega
  · refine ⟨A, X, I + n, J, K, by simp [word5, multValue, atomF, Int.add_mul]; omega, fun h => by simp [posRow, bget]; omega, ?_⟩
    intro e he hb; rw [bget_posRow _ _ _ _ _ e he] at hb ⊢
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;> simp at hb ⊢ <;> omega
  · refine ⟨A, X, I, J + n, K, by simp [word5, multValue, atomF, Int.add_mul]; omega, fun h => by simp [posRow, bget]; omega, ?_⟩
    intro e he hb; rw [bget_posRow _ _ _ _ _ e he] at hb ⊢
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;> simp at hb ⊢ <;> omega
  · refine ⟨A, X, I, J, K + n, by simp [word5, multValue, atomF, Int.add_mul]; omega, fun h => by simp [posRow, bget]; omega, ?_⟩
    intro e he hb; rw [bget_posRow _ _ _ _ _ e he] at hb ⊢
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;> simp at hb ⊢ <;> omega

theorem pureBits {v : Int} {A X I J K : Nat} (e : v = word5 a x i j k A X I J K) (c : Nat) (hc : c < 5)
    (h : ∀ d, d < 5 → bget (posRow A X I J K) d = true → d = c) :
    v = (([A, X, I, J, K].getD c 0 : Nat) : Int) * atomF a x i j k c := by
  have z : ∀ d, d < 5 → d ≠ c → [A, X, I, J, K].getD d 0 = 0 := by
    intro d hd ne
    have := h d hd
    rw [bget_posRow _ _ _ _ _ d hd] at this
    omega
  rw [e]; simp only [word5, multValue]
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 by omega) with rfl|rfl|rfl|rfl|rfl
  · have h1 : X = 0 := by have := z 1 (by omega) (by omega); simpa using this
    have h2 : I = 0 := by have := z 2 (by omega) (by omega); simpa using this
    have h3 : J = 0 := by have := z 3 (by omega) (by omega); simpa using this
    have h4 : K = 0 := by have := z 4 (by omega) (by omega); simpa using this
    simp [atomF, h1, h2, h3, h4]
  · have h0 : A = 0 := by have := z 0 (by omega) (by omega); simpa using this
    have h2 : I = 0 := by have := z 2 (by omega) (by omega); simpa using this
    have h3 : J = 0 := by have := z 3 (by omega) (by omega); simpa using this
    have h4 : K = 0 := by have := z 4 (by omega) (by omega); simpa using this
    simp [atomF, h0, h2, h3, h4]
  · have h0 : A = 0 := by have := z 0 (by omega) (by omega); simpa using this
    have h1 : X = 0 := by have := z 1 (by omega) (by omega); simpa using this
    have h3 : J = 0 := by have := z 3 (by omega) (by omega); simpa using this
    have h4 : K = 0 := by have := z 4 (by omega) (by omega); simpa using this
    simp [atomF, h0, h1, h3, h4]
  · have h0 : A = 0 := by have := z 0 (by omega) (by omega); simpa using this
    have h1 : X = 0 := by have := z 1 (by omega) (by omega); simpa using this
    have h2 : I = 0 := by have := z 2 (by omega) (by omega); simpa using this
    have h4 : K = 0 := by have := z 4 (by omega) (by omega); simpa using this
    simp [atomF, h0, h1, h2, h4]
  · have h0 : A = 0 := by have := z 0 (by omega) (by omega); simpa using this
    have h1 : X = 0 := by have := z 1 (by omega) (by omega); simpa using this
    have h2 : I = 0 := by have := z 2 (by omega) (by omega); simpa using this
    have h3 : J = 0 := by have := z 3 (by omega) (by omega); simpa using this
    simp [atomF, h0, h1, h2, h3]

section
variable {S} {p : Int} (C : Cell88 S a x i j k p)
include C

/-- **x rule** (E88 §1): a two-letter row containing `x` always has a mixed word. -/
theorem xRule (v : Int) (h2 : cntT (U5 S a x i j k v) = 2) (hx1 : bget (U5 S a x i j k v) 1 = true) :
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

end
end P20.Chk
