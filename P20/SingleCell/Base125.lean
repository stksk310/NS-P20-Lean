module

public import P20.SingleCell.Paired124

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS)

/-!
# E125H Base125: Single-cell infrastructure, mixed-entry lemma, surplus bounds, and E120-H common elimination

Built directly on `E124P` (`Paired124`), using only standard Lean 4.19.0 axioms.
-/

/-- A non-midpoint single-cell colour `{p, q}` (`p + a = mult x m = D_x`) in a minimally
    5-generated almost symmetric numerical semigroup of type ≥ 6 without crossings. -/
structure SingleCell125 (l g : List Int) (p q a x i j k : Int) (m : Nat) : Prop where
  t : S.LargeAS l g
  nc : S.NoCross
  fr : S.Frame a x i j k
  hp : S.P p
  hq : S.P q
  pq : p + q = S.F
  pqNe : p ≠ q
  exX : S.exclusive113 p x
  onlyCol : ∀ z, S.Atom z → (∃ h, S.Entry p h z) ∨ (∃ h, S.Entry q h z) → z = x
  cell : S.Entry p a x
  onlyP : ∀ s y, S.Entry p s y → s = a
  onlyQ : ∀ s y, ¬ S.Entry q s y
  kx : ∀ h, S.Atom h → S.P (p + a - h) → h = a
  critX : S.Critical x (m + 1)
  hA : p + a = mult x m
  mGe : 2 ≤ m

/-- Construct `SingleCell125` directly from the E120-T single-column hypothesis (`seen g p = 1`)
    via E124P's `singleCell124` and `uniqueExclusiveCol124`. -/
theorem SingleCell125.ofSeenOne {l g : List Int} {p0 : Int}
    (t : S.LargeAS l g) (nc : S.NoCross) (mp : p0 ∈ l) (lo : S.Low p0)
    (one : S.seen g p0 = 1) :
    ∃ p q a x i j k m, (p = p0 ∨ p = S.F - p0) ∧ S.SingleCell125 l g p q a x i j k m := by
  obtain ⟨r, a, x, i, j, k, orEq, _, fr, hr, mid, era, onlyP, onlyQ, kx, _⟩ :=
    S.singleCell124 t nc mp lo one
  obtain ⟨x', _, ex', onlyCol0⟩ := S.uniqueExclusiveCol124 t nc mp lo one
  have xx' : x = x' := by
    apply onlyCol0 x fr.hx
    rcases orEq with rfl | rfl
    · exact .inl ⟨a, era⟩
    · exact .inr ⟨a, era⟩
  subst x
  have exR : S.exclusive113 r x' := by
    rcases orEq with rfl | rfl
    · exact ex'
    · exact (S.exclusiveFlip117 x').mpr ex'
  have onlyColR : ∀ z, S.Atom z → (∃ h, S.Entry r h z) ∨ (∃ h, S.Entry (S.F - r) h z) → z = x' := by
    intro z hz h
    apply onlyCol0 z hz
    rcases orEq with rfl | rfl
    · exact h
    · rw [show S.F - (S.F - p0) = p0 by omega] at h; exact h.symm
  obtain ⟨_, _, m, critX, hA⟩ := (S.entryIff fr.hx).mp era
  have five : S.Five := ⟨g, t.nd, t.len, t.atoms⟩
  have mGe : 2 ≤ m := S.occupiedLong five t.asym t.complete t.big fr.hx ⟨r, a, era⟩ critX
  exact ⟨r, S.F - r, a, x', i, j, k, m, orEq,
    ⟨t, nc, fr, hr, S.reflect t.asym hr, by omega, by omega, exR, onlyColR, era, onlyP, onlyQ, kx,
      critX, hA, mGe⟩⟩

variable {S}

namespace SingleCell125

theorem neAtoms {l g : List Int} {p q a x i j k : Int} {m : Nat}
    (C : S.SingleCell125 l g p q a x i j k m) :
    ((a ≠ x ∧ a ≠ i ∧ a ≠ j ∧ a ≠ k) ∧ (x ≠ i ∧ x ≠ j ∧ x ≠ k) ∧ (i ≠ j ∧ i ≠ k) ∧ j ≠ k) := by
  have nd := C.fr.nd
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or] at nd
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10, -⟩ := nd
  exact ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10⟩

theorem memG {l g : List Int} {p q a x i j k : Int} {m : Nat}
    (C : S.SingleCell125 l g p q a x i j k m) :
    a ∈ g ∧ x ∈ g ∧ i ∈ g ∧ j ∈ g ∧ k ∈ g :=
  ⟨(C.t.atoms a).mpr C.fr.ha, (C.t.atoms x).mpr C.fr.hx, (C.t.atoms i).mpr C.fr.hi,
   (C.t.atoms j).mpr C.fr.hj, (C.t.atoms k).mpr C.fr.hk⟩

theorem five {l g : List Int} {p q a x i j k : Int} {m : Nat}
    (C : S.SingleCell125 l g p q a x i j k m) : S.Five :=
  ⟨g, C.t.nd, C.t.len, C.t.atoms⟩

theorem memLin5 {l g : List Int} {p q a x i j k : Int} {m : Nat}
    (C : S.SingleCell125 l g p q a x i j k m) {ca cx ci cj ck : Int}
    (ha : 0 ≤ ca) (hx : 0 ≤ cx) (hi : 0 ≤ ci) (hj : 0 ≤ cj) (hk : 0 ≤ ck) :
    S.mem (ca * a + cx * x + ci * i + cj * j + ck * k) :=
  S.add (S.add (S.add (S.add (S.scaleMem C.fr.ha.1 ha) (S.scaleMem C.fr.hx.1 hx))
    (S.scaleMem C.fr.hi.1 hi)) (S.scaleMem C.fr.hj.1 hj)) (S.scaleMem C.fr.hk.1 hk)

theorem notMemF {l g : List Int} {p q a x i j k : Int} {m : Nat}
    (C : S.SingleCell125 l g p q a x i j k m) {ca cx ci cj ck : Int}
    (ha : 0 ≤ ca) (hx : 0 ≤ cx) (hi : 0 ≤ ci) (hj : 0 ≤ cj) (hk : 0 ≤ ck)
    (eq : ca * a + cx * x + ci * i + cj * j + ck * k = S.F) : False :=
  S.gap (eq ▸ C.memLin5 ha hx hi hj hk)

theorem notMemPF {l g : List Int} {p q a x i j k r : Int} {m : Nat}
    (C : S.SingleCell125 l g p q a x i j k m) (hr : S.PF r) {ca cx ci cj ck : Int}
    (ha : 0 ≤ ca) (hx : 0 ≤ cx) (hi : 0 ≤ ci) (hj : 0 ≤ cj) (hk : 0 ≤ ck)
    (eq : ca * a + cx * x + ci * i + cj * j + ck * k = r) : False :=
  hr.1 (eq ▸ C.memLin5 ha hx hi hj hk)

theorem notUsesLin5 {l g : List Int} {p q a x i j k v u : Int} {m : Nat}
    (C : S.SingleCell125 l g p q a x i j k m) (nu : ¬ S.Uses v u) {ca cx ci cj ck : Int}
    (ha : 0 ≤ ca) (hx : 0 ≤ cx) (hi : 0 ≤ ci) (hj : 0 ≤ cj) (hk : 0 ≤ ck)
    (eq : ca * a + cx * x + ci * i + cj * j + ck * k = v - u) : False :=
  nu (S.via (C.memLin5 ha hx hi hj hk) eq)

theorem noBothUses {l g : List Int} {p q a x i j k u v : Int} {m : Nat}
    (C : S.SingleCell125 l g p q a x i j k m) (u1 : S.Uses (p + u) v) (u2 : S.Uses (q + v) u) :
    False := by
  unfold Uses at u1 u2
  exact S.gap (S.via (S.add u1 u2) (by have := C.pq; omega))

/-- `C_x = mult x (m + 1)` uses at least 3 distinct atoms (cannot have 2-support `{x, y}`). -/
theorem critXNotTwo {l g : List Int} {p q a x i j k : Int} {m : Nat}
    (C : S.SingleCell125 l g p q a x i j k m) {y : Int} (hy : S.Atom y) :
    ¬ (∀ z, S.Atom z → S.Uses (mult x (m + 1)) z → z = x ∨ z = y) := by
  intro only
  have ⟨⟨ax, _, _, _⟩, _, _, _⟩ := C.neAtoms
  have hCx : mult x (m + 1) = a + (p + x) := by rw [nextMult, ← C.hA]; omega
  have uA : S.Uses (mult x (m + 1)) a := S.usesOfAdd124 (C.hp.1.2 x C.fr.hx.1 C.fr.hx.2.1) (by omega)
  have yEqA : y = a := by
    rcases only a C.fr.ha uA with h | h
    · exact absurd h ax
    · exact h.symm
  subst y
  -- Then p + x has support ⊆ {a}, contradicting C.onlyP (p + a is the only entry on p)
  have hpxSingle : S.Single (p + x) a := by
    intro z hz uz
    have uzCx : S.Uses (mult x (m + 1)) z := by
      unfold Uses at uz ⊢
      exact S.via (S.add C.fr.ha.1 uz) (by omega)
    rcases only z hz uzCx with hzx | hza
    · subst z; exact absurd uz (S.noLoop C.hp.1 x)
    · exact hza
  have epx : S.Entry p x a := ⟨C.hp, C.fr.hx, hpxSingle⟩
  exact ax (C.onlyP x a epx).symm

/-- If a value `v = c * x + u` (`u ∈ S, 0 ≤ c`) has support `⊆ {x, y}`, then `c ≤ m`. -/
theorem xCoeffLe {l g : List Int} {p q a x i j k v y c u : Int} {m : Nat}
    (C : S.SingleCell125 l g p q a x i j k m) (hy : S.Atom y) (_hc : 0 ≤ c)
    (hu : S.mem u) (ev : v = c * x + u)
    (only : ∀ z, S.Atom z → S.Uses v z → z = x ∨ z = y) : c ≤ (m : Int) := by
  by_cases hgt : ((m + 1 : Nat) : Int) ≤ c
  · exfalso
    exact C.critXNotTwo hy (fun z hz uz => only z hz (S.critSubUses124 C.fr.hx hgt hu ev uz))
  · omega

/-- If moreover `¬S.Uses v a` and `0 < u`, then `c < m`. -/
theorem xCoeffLt {l g : List Int} {p q a x i j k v y c u : Int} {m : Nat}
    (C : S.SingleCell125 l g p q a x i j k m) (hy : S.Atom y) (hc : 0 ≤ c)
    (hu : S.mem u) (hup : 0 < u) (ev : v = c * x + u)
    (only : ∀ z, S.Atom z → S.Uses v z → z = x ∨ z = y)
    (na : ¬ S.Uses v a) : c < (m : Int) := by
  have hle := C.xCoeffLe hy hc hu ev only
  by_cases heq : c = (m : Int)
  · exfalso
    rw [heq, ← multValue x m, ← C.hA] at ev
    exact na (S.via (C.hp.1.2 u hu hup) (by omega))
  · omega

end SingleCell125

/-! ## General mixed-entry, minimality, and reflected-colour surplus lemmas -/

theorem noBothUsesPair125 {r s u v : Int} (hrs : r + s = S.F)
    (u1 : S.Uses (r + u) v) (u2 : S.Uses (s + v) u) : False := by
  unfold Uses at u1 u2
  exact S.gap (S.via (S.add u1 u2) (by omega))

/-- **Mixed-entry lemma (`E95-MX`)**: if `v = c * y + u` with `c ≥ β_y`, `u ∈ S`, `0 < u`,
    then every entry `Entry r b y` in column `y` gives `Uses v b`. -/
theorem mixedEntry125 {y v c u r b : Int} {β : Nat}
    (hy : S.Atom y) (cy : S.Critical y (β + 1))
    (hc : (β : Int) ≤ c) (hu : S.mem u) (hup : 0 < u) (ev : v = c * y + u)
    (er : S.Entry r b y) : S.Uses v b := by
  obtain ⟨hr, _, n, cy', eq⟩ := (S.entryIff hy).mp er
  have hn : n = β := Nat.succ.inj (S.criticalUnique cy' cy)
  subst n
  have h1 : S.mem ((c - (β : Int)) * y) := S.scaleMem hy.1 (by omega)
  have h2 : S.mem (r + u) := hr.1.2 u hu hup
  unfold Uses
  refine S.via (S.add h1 h2) ?_
  rw [ev, Int.sub_mul, ← multValue y β, ← eq]; omega

/-- If two values `v1, v2` both contain `D_y + (positive element of S)` and share no atom
    other than `y` in their supports, then column `y` is empty (`¬ FullAt y`). -/
theorem twoDisjointNoFull125 {y v1 v2 c1 c2 u1 u2 : Int} {β : Nat}
    (hy : S.Atom y) (cy : S.Critical y (β + 1))
    (hc1 : (β : Int) ≤ c1) (hu1 : S.mem u1) (hp1 : 0 < u1) (ev1 : v1 = c1 * y + u1)
    (hc2 : (β : Int) ≤ c2) (hu2 : S.mem u2) (hp2 : 0 < u2) (ev2 : v2 = c2 * y + u2)
    (disj : ∀ z, S.Atom z → S.Uses v1 z → S.Uses v2 z → z = y) :
    ¬ S.FullAt y := by
  rintro ⟨r, b, er⟩
  have u1b := S.mixedEntry125 hy cy hc1 hu1 hp1 ev1 er
  have u2b := S.mixedEntry125 hy cy hc2 hu2 hp2 ev2 er
  have byEq := disj b er.2.1 u1b u2b
  subst b
  exact S.noLoop er.1.1 y (S.atSingle er.1.1 hy er.2.2)

/-- If a value `v` with support `⊆ {u1, u2}` uses both `u1` and `u2`, and `C_{u1}` cannot have
    support `⊆ {u1, u2}`, then `v` has a genuine mixed word `A * u1 + B * u2` with `A, B ≥ 1`. -/
theorem mixedWordOfNotTwo125 {v u1 u2 : Int} {β1 : Nat}
    (hm : S.mem v) (h1 : S.Atom u1) (h2 : S.Atom u2) (ne : u1 ≠ u2)
    (c1 : S.Critical u1 (β1 + 1))
    (only : ∀ z, S.Atom z → S.Uses v z → z = u1 ∨ z = u2)
    (uv1 : S.Uses v u1) (uv2 : S.Uses v u2)
    (notTwo : ¬ (∀ z, S.Atom z → S.Uses (mult u1 (β1 + 1)) z → z = u1 ∨ z = u2)) :
    ∃ A B : Int, 1 ≤ A ∧ 1 ≤ B ∧ v = A * u1 + B * u2 := by
  obtain ⟨A, B, hA, hB, eq⟩ := usesWord (S := S) hm h1 only uv1
  by_cases hB0 : B = 0
  · exfalso
    rw [hB0, Int.zero_mul, Int.add_zero] at eq
    have ge := S.critGeOfUses124 h1 h2 (Ne.symm ne) c1 (by omega) (eq ▸ uv2)
    exact notTwo (fun z hz uz => only z hz (S.critSubUses124 h1 ge S.zero (by omega) uz))
  · exact ⟨A, B, hA, by omega, eq⟩

/-- Well-ordering on `Nat`: any inhabited predicate on `Nat` has a least witness. -/
theorem minExistsNat125 (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ k < n, ¬ P k := by
  obtain ⟨N, hN⟩ := h
  suffices ∀ M, (∃ n ≤ M, P n) → ∃ n, P n ∧ ∀ k < n, ¬ P k from this N ⟨N, Nat.le_refl _, hN⟩
  intro M
  induction M with
  | zero =>
    rintro ⟨n, hn, hPn⟩
    have : n = 0 := by omega
    subst this
    exact ⟨0, hPn, fun k hk => by omega⟩
  | succ M ih =>
    intro hex
    by_cases hprev : ∃ n ≤ M, P n
    · exact ih hprev
    · obtain ⟨n, hle, hPn⟩ := hex
      have hne : n = M + 1 := by
        by_cases hlt : n ≤ M
        · exact absurd ⟨n, hlt, hPn⟩ hprev
        · omega
      subst hne
      exact ⟨M + 1, hPn, fun k hk hPk => hprev ⟨k, by omega, hPk⟩⟩

/-- Surplus bound: two rows of support `≥ 3` on the same colour (either layer) with distinct
    inputs force `2 ≤ num g (exclusive113 r1)`. -/
theorem exGeTwoOfTwoThreeSameColour125 {l g : List Int} {r1 r2 i1 i2 : Int}
    (t : S.LargeAS l g) (nc : S.NoCross)
    (hr1 : S.P r1) (same : r2 = r1 ∨ r2 = S.F - r1)
    (m1 : i1 ∈ g) (m2 : i2 ∈ g) (ne : i1 ≠ i2)
    (h1 : 3 ≤ S.occ g (r1 + i1)) (h2 : 3 ≤ S.occ g (r2 + i2)) :
    2 ≤ num g (S.exclusive113 r1) := by
  obtain ⟨idE, _⟩ := S.identity117 t nc hr1
  have hv1 := S.valGeTwiceOcc124 g r1 i1
  have hv2 := S.valGeTwiceOcc124 g r2 i2
  have hq := S.surplusNonneg117 g (S.F - r1)
  rcases same with e | e
  · rw [e] at hv2 h2
    have hrow := S.surplusGeTwoRows124 t.nd m1 m2 ne (r := r1)
    by_cases mid : r1 = S.F - r1
    · rw [if_pos mid] at idE; omega
    · rw [if_neg mid] at idE; omega
  · rw [e] at hv2 h2
    by_cases mid : r1 = S.F - r1
    · rw [← mid] at hv2 h2
      have hrow := S.surplusGeTwoRows124 t.nd m1 m2 ne (r := r1)
      rw [if_pos mid] at idE; omega
    · have ha := S.surplusGeOneRow124 t.nd m1 (r := r1)
      have hb := S.surplusGeOneRow124 t.nd m2 (r := S.F - r1)
      rw [if_neg mid] at idE; omega

/-- Surplus bound: for a non-midpoint colour `r ≠ F - r`, two rows of support `≥ 3` on the
    SAME input `i` in opposite layers (`r + i` and `(F - r) + i`) force `2 ≤ exclusive`. -/
theorem exGeTwoOfReflSameInput125 {l g : List Int} {r i : Int}
    (t : S.LargeAS l g) (nc : S.NoCross)
    (hr : S.P r) (nmid : r ≠ S.F - r) (mi : i ∈ g)
    (h1 : 3 ≤ S.occ g (r + i)) (h2 : 3 ≤ S.occ g (S.F - r + i)) :
    2 ≤ num g (S.exclusive113 r) := by
  obtain ⟨idE, _⟩ := S.identity117 t nc hr
  have hv1 := S.valGeTwiceOcc124 g r i
  have hv2 := S.valGeTwiceOcc124 g (S.F - r) i
  have ha := S.surplusGeOneRow124 t.nd mi (r := r)
  have hb := S.surplusGeOneRow124 t.nd mi (r := S.F - r)
  rw [if_neg nmid] at idE; omega

/-- Surplus bound: for `r ≠ F - r`, one row `≥ 3` on `r` and two rows `≥ 3` on `F - r`
    (with distinct inputs `i2 ≠ i3`) force `3 ≤ num g (exclusive113 r)`. -/
theorem exGeThreeOfThreeRows125 {l g : List Int} {r i1 i2 i3 : Int}
    (t : S.LargeAS l g) (nc : S.NoCross)
    (hr : S.P r) (nmid : r ≠ S.F - r)
    (m1 : i1 ∈ g) (m2 : i2 ∈ g) (m3 : i3 ∈ g) (ne23 : i2 ≠ i3)
    (h1 : 3 ≤ S.occ g (r + i1)) (h2 : 3 ≤ S.occ g (S.F - r + i2))
    (h3 : 3 ≤ S.occ g (S.F - r + i3)) :
    3 ≤ num g (S.exclusive113 r) := by
  obtain ⟨idE, _⟩ := S.identity117 t nc hr
  have hv1 := S.valGeTwiceOcc124 g r i1
  have hv2 := S.valGeTwiceOcc124 g (S.F - r) i2
  have hv3 := S.valGeTwiceOcc124 g (S.F - r) i3
  have ha := S.surplusGeOneRow124 t.nd m1 (r := r)
  have hb := S.surplusGeTwoRows124 t.nd m2 m3 ne23 (r := S.F - r)
  rw [if_neg nmid] at idE; omega

/-- If `x` is owned by `r1`, `r2` is a different colour, and `K_i = ∅, K_k = ∅`, then `r2`
    cannot have `2 ≤ num g (exclusive113 r2)` (since a third colour needs a 4th column!). -/
theorem noTwoExclusiveWhenTwoEmpty125 {l g : List Int} {r1 r2 z1 z2 : Int}
    (t : S.LargeAS l g) (nc : S.NoCross)
    (hr1 : S.P r1) (_hr2 : S.P r2) (diff : r2 ≠ r1 ∧ r2 ≠ S.F - r1)
    (m1 : z1 ∈ g) (m2 : z2 ∈ g) (ne12 : z1 ≠ z2)
    (e1 : ¬ S.FullAt z1) (e2 : ¬ S.FullAt z2)
    (h2 : 2 ≤ num g (S.exclusive113 r2)) : False := by
  obtain ⟨r3, hr3, nr31, nr31', nr32, nr32'⟩ := S.thirdColour124 (r1 := r1) (r2 := r2) t
  have ho1 := S.exclusiveOwned124 t nc hr1
  have ho3 := S.exclusiveOwned124 t nc hr3
  have hsum := S.sumExclusiveThree124 (g := g) (r1 := r1) (r2 := r2) (r3 := r3)
    diff ⟨nr31, nr31'⟩ ⟨nr32, nr32'⟩
  have hle := S.fullAtBoundTwoEmpty124 t.nd t.len m1 m2 ne12 e1 e2
  omega

/-- If `r1, r2` are distinct colours, `z1` is empty (`≤ 4` non-empty columns), and
    `3 ≤ num g (exclusive113 r2)`, then contradiction (third colour needs ≥ 1, `r1` needs ≥ 1). -/
theorem noThreeExclusiveWhenOneEmpty125 {l g : List Int} {r1 r2 z1 : Int}
    (t : S.LargeAS l g) (nc : S.NoCross)
    (hr1 : S.P r1) (_hr2 : S.P r2) (diff : r2 ≠ r1 ∧ r2 ≠ S.F - r1)
    (m1 : z1 ∈ g) (e1 : ¬ S.FullAt z1)
    (h3 : 3 ≤ num g (S.exclusive113 r2)) : False := by
  obtain ⟨r3, hr3, nr31, nr31', nr32, nr32'⟩ := S.thirdColour124 (r1 := r1) (r2 := r2) t
  have ho1 := S.exclusiveOwned124 t nc hr1
  have ho3 := S.exclusiveOwned124 t nc hr3
  have hsum := S.sumExclusiveThree124 (g := g) (r1 := r1) (r2 := r2) (r3 := r3)
    diff ⟨nr31, nr31'⟩ ⟨nr32, nr32'⟩
  have hle := S.fullAtBoundEmpty124 t.nd t.len m1 e1
  omega

/-- If `r1, r2, r3` are pairwise distinct colours, `z1` is empty, `2 ≤ exclusive r2`,
    and `2 ≤ exclusive r3`, then contradiction (`1 + 2 + 2 = 5 ≤ 4`). -/
theorem noTwoTwoWhenOneEmpty125 {l g : List Int} {r1 r2 r3 z1 : Int}
    (t : S.LargeAS l g) (nc : S.NoCross)
    (hr1 : S.P r1) (d12 : r2 ≠ r1 ∧ r2 ≠ S.F - r1)
    (d13 : r3 ≠ r1 ∧ r3 ≠ S.F - r1) (d23 : r3 ≠ r2 ∧ r3 ≠ S.F - r2)
    (m1 : z1 ∈ g) (e1 : ¬ S.FullAt z1)
    (h2 : 2 ≤ num g (S.exclusive113 r2)) (h3 : 2 ≤ num g (S.exclusive113 r3)) : False := by
  have ho1 := S.exclusiveOwned124 t nc hr1
  have hsum := S.sumExclusiveThree124 (g := g) (r1 := r1) (r2 := r2) (r3 := r3) d12 d13 d23
  have hle := S.fullAtBoundEmpty124 t.nd t.len m1 e1
  omega

/-! ## E120-H Common Elimination (`schema.md` + `A.md` §1 + `BB.md`) -/

private theorem commonAlg125 {a x i j k p q M C' D V W R S' : Int} {m : Nat}
    (hA : p + a = (m : Int) * x)
    (hpk : p + k = ((m : Int) - 1) * x + M * j)
    (hpi : p + i = C' * j + D * k)
    (hqi : q + i = V * a + W * k)
    (hqj : q + j = R * a + S' * x) :
    (R + 1 - V) * a + (C' - 1) * j = ((m : Int) - S') * x + (W - D) * k := by
  have h1 : (p + a) + (q + i) + j = (p + i) + (q + j) + a := by omega
  rw [hA, hqi, hpi, hqj] at h1
  simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at h1 ⊢
  omega

private theorem commonWkAlg125 {a x i j k p M D h : Int} {m : Nat}
    (hxk : x + k = a + M * j)
    (hpk : p + k = ((m : Int) - 1) * x + M * j)
    (hpi : p + i = (1 + h * M) * j + D * k) :
    (D + h + 1) * k = ((m : Int) - 1 - h) * x + i + h * a + (M - 1) * j := by
  have h1 : (p + i) + k = (p + k) + i := by omega
  rw [hpi, hpk] at h1
  have h2 : h * x + h * k = h * a + h * (M * j) := by
    rw [← Int.mul_add, hxk, Int.mul_add]
  have h3 : (h * M) * j = h * (M * j) := Int.mul_assoc h M j
  simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at h1 h2 ⊢
  omega

/-- **E120-H Common Elimination**: once `x + k = a + M * j`, `p + k = (m - 1) * x + M * j`,
    `p + i = C' * j + D * k`, `q + i = V * a + W * k`, `q + j = R * a + S' * x` with
    `V ≤ R + 1`, `S' ≤ m`, `¬Uses (p + i) a`, `¬Uses (q + i) j`, all four parameters lock
    to a single nonnegative integer difference `h = m - S' = W - D = R + 1 - V = (C' - 1) / M`,
    and `(W + 1) * k = (S' - 1) * x + i + h * a + (M - 1) * j`. -/
theorem commonElim125 {l g : List Int} {p q a x i j k M C' D V W R S' : Int} {m : Nat}
    (C : S.SingleCell125 l g p q a x i j k m)
    (hM : 1 ≤ M) (hC' : 1 ≤ C') (hD : 1 ≤ D) (hV : 1 ≤ V) (_hW : 1 ≤ W)
    (_hR : 1 ≤ R) (hS' : 1 ≤ S') (hS'le : S' ≤ (m : Int))
    (hxk : x + k = a + M * j)
    (hpk : p + k = ((m : Int) - 1) * x + M * j)
    (hpi : p + i = C' * j + D * k)
    (hqi : q + i = V * a + W * k)
    (hqj : q + j = R * a + S' * x)
    (npiA : ¬ S.Uses (p + i) a)
    (nqiJ : ¬ S.Uses (q + i) j)
    (hδ : V ≤ R + 1) :
    ∃ h : Int, 0 ≤ h ∧ (m : Int) = S' + h ∧ W = D + h ∧ R = V + h - 1 ∧ C' = 1 + h * M ∧
      (W + 1) * k = (S' - 1) * x + i + h * a + (M - 1) * j := by
  have ⟨⟨ax, ai, aj, ak⟩, ⟨xi, xj, xk⟩, ⟨ij, ik⟩, jk⟩ := C.neAtoms
  have hAm : p + a = (m : Int) * x := by rw [C.hA, multValue]
  have hDiff : (R + 1 - V) * a + (C' - 1) * j = ((m : Int) - S') * x + (W - D) * k :=
    commonAlg125 hAm hpk hpi hqi hqj
  -- 1. D ≤ W (else (m - S') * x uses k, or if S' = m then a/j uses k? No: move (D - W) * k to LHS!)
  have hDleW : D ≤ W := by
    by_cases hgt : W < D
    · exfalso
      have hSub : ((m : Int) - S') * x = (R + 1 - V) * a + (C' - 1) * j + (D - W) * k := by
        simp only [Int.sub_mul] at hDiff ⊢; omega
      have hSgl : S.Single (((m : Int) - S') * x) x := by
        have lt : ((m : Int) - S').toNat < m + 1 := by omega
        have eq : mult x ((m : Int) - S').toNat = ((m : Int) - S') * x := by
          rw [multValue, show (((m : Int) - S').toNat : Int) = (m : Int) - S' by omega]
        rw [← eq]; exact S.shortSingle C.critX lt
      have uk : S.Uses (((m : Int) - S') * x) k :=
        S.usesOfScale124 C.fr.hk (c := D - W) (by omega)
          (S.add (S.scaleMem C.fr.ha.1 (n := R + 1 - V) (by omega))
            (S.scaleMem C.fr.hj.1 (n := C' - 1) (by omega))) (by omega)
      exact xk (hSgl k C.fr.hk uk).symm
    · omega
  -- 2. h = min (m - S') (W - D) ≥ 0
  let h : Int := min ((m : Int) - S') (W - D)
  have hh0 : 0 ≤ h := by simp only [h]; omega
  have hhm : h ≤ (m : Int) - S' := Int.min_le_left _ _
  have hhw : h ≤ W - D := Int.min_le_right _ _
  have hRed : (R + 1 - V - h) * a + (C' - 1 - h * M) * j =
      ((m : Int) - S' - h) * x + (W - D - h) * k := by
    have h2 : h * x + h * k = h * a + h * (M * j) := by
      rw [← Int.mul_add, hxk, Int.mul_add]
    have h3 : (h * M) * j = h * (M * j) := Int.mul_assoc h M j
    simp only [Int.sub_mul] at hDiff ⊢; omega
  -- 3. δ ≥ h (else p + i uses a)
  have hδge : h ≤ R + 1 - V := by
    by_cases hlt : R + 1 - V < h
    · exfalso
      have hCge : 0 ≤ C' - 1 - h * M := by
        -- Wait: what if C' - 1 < h * M too? If both < 0, LHS < 0 while RHS ≥ 0!
        by_cases hc' : C' - 1 - h * M < 0
        · exfalso
          have hL : (R + 1 - V - h) * a + (C' - 1 - h * M) * j < 0 := by
            have p1 : (R + 1 - V - h) * a < 0 := by
              have := Int.mul_le_mul_of_nonneg_right (by omega : R + 1 - V - h ≤ -1)
                (by have := C.fr.ha.2.1; omega : (0 : Int) ≤ a)
              have := C.fr.ha.2.1; omega
            have p2 : (C' - 1 - h * M) * j < 0 := by
              have := Int.mul_le_mul_of_nonneg_right (by omega : C' - 1 - h * M ≤ -1)
                (by have := C.fr.hj.2.1; omega : (0 : Int) ≤ j)
              have := C.fr.hj.2.1; omega
            omega
          have hR0 : 0 ≤ ((m : Int) - S' - h) * x + (W - D - h) * k :=
            Int.add_nonneg (Int.mul_nonneg (by omega) (by have := C.fr.hx.2.1; omega))
              (Int.mul_nonneg (by omega) (by have := C.fr.hk.2.1; omega))
          omega
        · omega
      -- Now (C' - 1 - h * M) * j = (h - (R + 1 - V)) * a + ... ≤ C' * j inside p + i!
      have hCj : C' * j = (h - (R + 1 - V)) * a + ((m : Int) - S' - h) * x +
          (W - D - h) * k + (1 + h * M) * j := by
        simp only [Int.sub_mul, Int.add_mul, Int.one_mul] at hRed ⊢; omega
      have h1hM : 0 ≤ 1 + h * M := by
        have := Int.mul_nonneg hh0 (by omega : (0 : Int) ≤ M); omega
      have uA : S.Uses (p + i) a :=
        S.usesOfScale124 C.fr.ha (c := h - (R + 1 - V)) (by omega)
          (S.add (S.add (S.add (S.scaleMem C.fr.hx.1 (n := (m : Int) - S' - h) (by omega))
            (S.scaleMem C.fr.hk.1 (n := W - D - h) (by omega)))
            (S.scaleMem C.fr.hj.1 h1hM))
            (S.scaleMem C.fr.hk.1 (n := D) (by omega))) (by omega)
      exact npiA uA
    · omega
  -- 4. C' - 1 ≥ h * M (else q + j uses j, contradicting noLoop!)
  have hCge : h * M ≤ C' - 1 := by
    by_cases hlt : C' - 1 < h * M
    · exfalso
      have hRa : R * a = (h * M - (C' - 1)) * j + ((m : Int) - S' - h) * x +
          (W - D - h) * k + (V - 1 + h) * a := by
        simp only [Int.sub_mul, Int.add_mul, Int.one_mul] at hRed ⊢; omega
      have uJ : S.Uses (q + j) j :=
        S.usesOfScale124 C.fr.hj (c := h * M - (C' - 1)) (by omega)
          (S.add (S.add (S.add (S.scaleMem C.fr.hx.1 (n := (m : Int) - S' - h) (by omega))
            (S.scaleMem C.fr.hk.1 (n := W - D - h) (by omega)))
            (S.scaleMem C.fr.ha.1 (n := V - 1 + h) (by omega)))
            (S.scaleMem C.fr.hx.1 (n := S') (by omega))) (by omega)
      exact S.noLoop C.hq.1 j uJ
    · omega
  -- 5. W - D = h (else m - S' = h, so C' = 1 + h * M, and (D + h + 1) * k ≤ W * k gives Uses (q + i) i!)
  have hWD : W - D = h := by
    by_cases hgt : h < W - D
    · exfalso
      have hmS : (m : Int) - S' = h := by simp only [h] at hgt ⊢; omega
      rw [hmS, Int.sub_self, Int.zero_mul, Int.zero_add] at hRed
      have hCeq : C' = 1 + h * M := by
        by_cases hcne : C' - 1 - h * M = 0
        · omega
        · exfalso
          have uJ : S.Uses (q + i) j :=
            S.usesOfScale124 C.fr.hj (c := C' - 1 - h * M) (by omega)
              (S.add (S.add (S.scaleMem C.fr.ha.1 (n := V) (by omega))
                (S.scaleMem C.fr.hk.1 (n := D + h) (by omega)))
                (S.scaleMem C.fr.ha.1 (n := R + 1 - V - h) (by omega))) (by
                  rw [hqi]; simp only [Int.add_mul, Int.sub_mul] at hRed ⊢; omega)
          exact nqiJ uJ
      have hWk := commonWkAlg125 (m := m) (h := h) hxk hpk (hCeq ▸ hpi)
      have uI : S.Uses (q + i) i :=
        S.usesOfAdd124
          (S.add (S.add (S.scaleMem C.fr.ha.1 (n := V) (by omega))
            (S.scaleMem C.fr.hk.1 (n := W - (D + h + 1)) (by omega)))
            (S.add (S.add (S.scaleMem C.fr.hx.1 (n := (m : Int) - 1 - h) (by omega))
              (S.scaleMem C.fr.ha.1 hh0))
              (S.scaleMem C.fr.hj.1 (n := M - 1) (by omega))))
          (by rw [hqi]; simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at hWk ⊢; omega)
      exact S.noLoop C.hq.1 i uI
    · omega
  -- 6. Remaining RHS is (m - S' - h) * x (subcritical!), so both sides are 0!
  rw [hWD, Int.sub_self, Int.zero_mul, Int.add_zero] at hRed
  have hSgl : S.Single (((m : Int) - S' - h) * x) x := by
    have lt : ((m : Int) - S' - h).toNat < m + 1 := by omega
    have eq : mult x ((m : Int) - S' - h).toNat = ((m : Int) - S' - h) * x := by
      rw [multValue, show (((m : Int) - S' - h).toNat : Int) = (m : Int) - S' - h by omega]
    rw [← eq]; exact S.shortSingle C.critX lt
  have hR0 : R + 1 - V - h = 0 := by
    by_cases hne : R + 1 - V - h = 0; exact hne
    exfalso
    have uA : S.Uses (((m : Int) - S' - h) * x) a :=
      S.usesOfScale124 C.fr.ha (c := R + 1 - V - h) (by omega)
        (S.scaleMem C.fr.hj.1 (n := C' - 1 - h * M) (by omega)) (by omega)
    exact ax (hSgl a C.fr.ha uA)
  have hC0 : C' - 1 - h * M = 0 := by
    by_cases hne : C' - 1 - h * M = 0; exact hne
    exfalso
    have uJ : S.Uses (((m : Int) - S' - h) * x) j :=
      S.usesOfScale124 C.fr.hj (c := C' - 1 - h * M) (by omega)
        (S.scaleMem C.fr.ha.1 (n := R + 1 - V - h) (by omega)) (by omega)
    exact xj (hSgl j C.fr.hj uJ).symm
  have hmS : (m : Int) - S' - h = 0 := by
    rw [hR0, hC0] at hRed; simp at hRed
    by_cases hne : (m : Int) - S' - h = 0; exact hne
    exfalso
    have := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ (m : Int) - S' - h)
      (by have := C.fr.hx.2.1; omega : (0 : Int) ≤ x)
    have := C.fr.hx.2.1; omega
  have hCeq : C' = 1 + h * M := by omega
  have hWk := commonWkAlg125 (m := m) (h := h) hxk hpk (hCeq ▸ hpi)
  refine ⟨h, hh0, by omega, by omega, by omega, hCeq, ?_⟩
  rw [show W + 1 = D + h + 1 by omega, show S' - 1 = (m : Int) - 1 - h by omega]
  exact hWk

end
end P20.NS
