module

public import P20.LastCases.Single138
public import P20.Assembly.Rest129

@[expose] public section

/-!
# E138N Bridge138: a thin colour with a shared column is a one-mark-one-edge `Setup`

From `LargeAS`, `TwoInputs` and `NoCross`, a low colour `p` with `Thin l g p` and a column `x`
counted by `p` that also has an entry of another colour gives a `Setup` (edge `x`, mark the
stamp of `p`).
-/
namespace P20.E138
open P20 P20.NS

variable {S : NS} {l g : List Int}

theorem num_compl (l : List Int) (q : Int → Prop) :
    num l q + num l (fun z => ¬ q z) = l.length := by
  unfold num
  rw [← totAdd]
  have : ∀ z ∈ l, bit (q z) + bit (¬ q z) = 1 := by
    intro z _
    by_cases h : q z
    · rw [hit h, miss (fun h' => h' h)]; rfl
    · rw [miss h, hit h]; rfl
  rw [totEq this, totConst]; omega

theorem num_three {q : Int → Prop} (nd : l.Nodup) {a b c : Int} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (qa : q a) (qb : q b) (qc : q c) (n1 : a ≠ b) (n2 : a ≠ c) (n3 : b ≠ c) : 3 ≤ num l q := by
  have e := numExact (q := fun z => z = a ∨ z = b ∨ z = c) (d := [a, b, c]) nd
    (fun z => by simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor
                 · rintro (rfl | rfl | rfl) <;> simp_all
                 · rintro ⟨_, h⟩; exact h)
    (by simp [n1, n2, n3])
  have m := numMono (l := l) (q := fun z => z = a ∨ z = b ∨ z = c) (r := q)
    (fun z _ h => by rcases h with rfl | rfl | rfl <;> assumption)
  simp at e; omega

/-- three entries in one column have two equal inputs -/
theorem two_of (t : S.LargeAS l g) (two : S.TwoInputs g) :
    ∀ z u h1 v h2 w h3, S.Atom z → S.Entry u h1 z → S.Entry v h2 z → S.Entry w h3 z →
      h1 = h2 ∨ h1 = h3 ∨ h2 = h3 := by
  intro z u h1 v h2 w h3 hz e1 e2 e3
  apply Classical.byContradiction
  intro hn
  simp only [not_or] at hn
  have le := two z hz u h1 e1
  have s2 := S.sameColumn hz e1 e2
  have s3 := S.sameColumn hz e1 e3
  have := num_three (q := fun h => S.P (u + h1 - h)) t.nd ((t.atoms _).mpr e1.2.1) ((t.atoms _).mpr e2.2.1)
    ((t.atoms _).mpr e3.2.1) (by simpa using e1.1) (by show S.P (u + h1 - h2); rw [show u + h1 - h2 = v by omega]; exact e2.1)
    (by show S.P (u + h1 - h3); rw [show u + h1 - h3 = w by omega]; exact e3.1) hn.1 hn.2.1 hn.2.2
  unfold inp at le
  omega

/-- the column of a single value is an atom -/
theorem col_atom {p h z : Int} (e : S.Entry p h z) : S.Atom z := by
  obtain ⟨b, hb, ub⟩ := S.anyUse (e.1.1.2 _ e.2.1.1 e.2.1.2.1)
    (by have := S.pfPositive e.1.1; have := e.2.1.2.1; omega)
  have := e.2.2 b hb ub; subst this; exact hb

theorem input_ne_col {p h z : Int} (e : S.Entry p h z) : h ≠ z := by
  rintro rfl
  exact S.noLoop e.1.1 h (S.atSingle e.1.1 e.2.1 e.2.2)

/-- five atoms: any three distinct ones extend to a frame -/
theorem frameOf (t : S.LargeAS l g) {a x i : Int} (ha : S.Atom a) (hx : S.Atom x) (hi : S.Atom i)
    (n1 : a ≠ x) (n2 : a ≠ i) (n3 : x ≠ i) : ∃ j k, S.Frame a x i j k := by
  have c3 := numExact (l := g) (q := fun z => z = a ∨ z = x ∨ z = i) (d := [a, x, i]) t.nd
    (fun z => by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨(t.atoms _).mpr ha, .inl rfl⟩
        · exact ⟨(t.atoms _).mpr hx, .inr (.inl rfl)⟩
        · exact ⟨(t.atoms _).mpr hi, .inr (.inr rfl)⟩
      · rintro ⟨_, h⟩; exact h)
    (by simp [n1, n2, n3])
  have cc := num_compl g (fun z => z = a ∨ z = x ∨ z = i)
  obtain ⟨d, dn, de, dl⟩ := selectNum t.nd (fun z => ¬ (z = a ∨ z = x ∨ z = i))
  rw [t.len] at cc
  simp at c3
  have hdl : d.length = 2 := by omega
  match d, dn, de, hdl with
  | [j, k], dn, de, _ =>
    have hj := (de j).mp (by simp)
    have hk := (de k).mp (by simp)
    have jk : j ≠ k := by simpa using dn
    refine ⟨j, k, ha, hx, hi, (t.atoms _).mp hj.1, (t.atoms _).mp hk.1, fun b hb => ?_, ?_⟩
    · have hb' := (t.atoms b).mpr hb
      by_cases h : b = a ∨ b = x ∨ b = i
      · rcases h with rfl | rfl | rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl rfl))
        · exact .inl rfl
      · have := (de b).mpr ⟨hb', h⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl
        · exact .inr (.inr (.inr (.inl rfl)))
        · exact .inr (.inr (.inr (.inr rfl)))
    · simp only [not_or] at hj hk
      simp [n1, n2, n3, jk, Ne.symm hj.2.1, Ne.symm hj.2.2.1, Ne.symm hj.2.2.2,
        Ne.symm hk.2.1, Ne.symm hk.2.2.1, Ne.symm hk.2.2.2]

theorem pickY {a x i j k w : Int} (fr : S.Frame a x i j k) (hw : S.Atom w) (hwx : w ≠ x) :
    ∃ y : Nat, y < 5 ∧ y ≠ 1 ∧ atomOf a x i j k y = w := by
  rcases fr.gen w hw with rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, by omega, by omega, rfl⟩
  · exact ⟨0, by omega, by omega, rfl⟩
  · exact absurd rfl hwx
  · exact ⟨3, by omega, by omega, rfl⟩
  · exact ⟨4, by omega, by omega, rfl⟩

theorem counted_of {p u h z : Int} (hp : S.Low p) (hu : u = p ∨ u = S.F - p) (e : S.Entry u h z) :
    S.Counted p z := by
  refine ⟨hp, ?_⟩
  rcases hu with rfl | rfl
  · exact .inl ⟨h, e⟩
  · exact .inr ⟨h, e⟩

/-- a low colour on a column, its member and input -/
theorem member_of {p z : Int} (c : S.Counted p z) :
    ∃ u h, (u = p ∨ u = S.F - p) ∧ S.Entry u h z := by
  rcases c.2 with ⟨h, e⟩ | ⟨h, e⟩
  · exact ⟨p, h, .inl rfl, e⟩
  · exact ⟨S.F - p, h, .inr rfl, e⟩

/-- **Bridge.** A thin low colour `p` with a column `x` that also has an entry `r₀ + i` of another
colour (low or mid) and is not the stamp of `p`. -/
theorem thinSetupCore (t : S.LargeAS l g) (two : S.TwoInputs g) (nc : S.NoCross)
    {p : Int} (th : S.Thin l g p) {x : Int} (hx : x ∈ g) (cx : S.Counted p x)
    {r₀ i : Int} (ei : S.Entry r₀ i x) (hr1 : r₀ ≠ p) (hr2 : r₀ ≠ S.F - p) (hpl : p ∈ l)
    (hst : S.degree l x = 1 → S.CenterAt x) :
    ∃ a j k p₀ : Int, ∃ y : Nat, Setup S a x i j k p₀ (S.F - p₀) r₀ (S.F - r₀) y ∧
      (p₀ = p ∨ p₀ = S.F - p) ∧
      S.degree l (atomOf a x i j k y) = 1 ∧ ¬ S.CenterAt (atomOf a x i j k y) := by
  have hpL : S.Low p := cx.1
  have xa : S.Atom x := (t.atoms x).mp hx
  -- the stamp column
  obtain ⟨w, hwg, cw, dw, nw⟩ := (numPos (w := fun z => S.Counted p z ∧ S.degree l z = 1 ∧ ¬ S.CenterAt z) t.nd).mp
    (by have := th.2; unfold stamps at this; omega)
  have wa : S.Atom w := (t.atoms w).mp hwg
  have dle : num l (fun r => S.Counted r w) ≤ 1 := by unfold degree at dw; omega
  have hwx : w ≠ x := by
    intro e; subst e
    exact nw (hst dw)
  -- members on the edge column
  obtain ⟨p₀, a, hp₀, ea⟩ := member_of cx
  have hrp : r₀ ≠ p₀ := by omega
  have hrq : r₀ ≠ S.F - p₀ := by omega
  have hai : a ≠ i := by
    rintro rfl; have := S.sameColumn xa ea ei; omega
  obtain ⟨j, k, fr⟩ := frameOf t ea.2.1 xa ei.2.1 (input_ne_col ea)
    hai (input_ne_col ei).symm
  obtain ⟨y, hy5, hy1, hyw⟩ := pickY fr wa hwx
  have P0 : S.P p₀ := ea.1
  refine ⟨a, j, k, p₀, y, ⟨t.asym, fr, P0, S.reflect t.asym P0, by omega, ?_, ei.1, by omega,
    ea, ei, hrp, hrq, two_of t two, hy5, hy1, ?_, ?_, ?_, nc⟩, hp₀, hyw ▸ dw, hyw ▸ nw⟩
  · unfold Low at hpL; omega
  · -- cols
    intro h z e
    rw [hyw]
    have hc : S.Counted p z := by
      rcases e with e | e
      · exact counted_of hpL hp₀ e
      · exact counted_of hpL (by omega) e
    apply Classical.byContradiction
    intro hn
    simp only [not_or] at hn
    have za : S.Atom z := by rcases e with e | e <;> exact col_atom e
    have := num_three t.nd hx hwg ((t.atoms z).mpr za) cx cw hc (Ne.symm hwx)
      (Ne.symm hn.1) (Ne.symm hn.2)
    have := th.1; unfold seen at this; omega
  · -- stampY
    intro u h e
    rw [hyw] at e
    have Pu : S.P u := e.1
    have ul : u ∈ l := (t.complete.2 u).mpr Pu
    by_cases hm : u + u = S.F
    · exact absurd ⟨u, h, hm, e⟩ nw
    by_cases hlow : u + u < S.F
    · have cu : S.Counted u w := counted_of hlow (.inl rfl) e
      have := numUnique t.complete.1 dle ul hpl cu cw
      subst this
      rcases hp₀ with h0 | h0
      · exact .inl h0.symm
      · exact .inr (by omega)
    · have ul' : S.F - u ∈ l := (t.complete.2 _).mpr (S.reflect t.asym Pu)
      have cu : S.Counted (S.F - u) w :=
        counted_of (show S.F - u + (S.F - u) < S.F by omega) (.inr (by omega)) e
      have := numUnique t.complete.1 dle ul' hpl cu cw
      rcases hp₀ with h0 | h0
      · exact .inr (by omega)
      · exact .inl (by omega)
  · -- markEx
    rw [hyw]
    obtain ⟨u, h, hu, e⟩ := member_of cw
    refine ⟨h, ?_⟩
    rcases hp₀ with h0 | h0 <;> rcases hu with h1 | h1
    · exact .inl (by rw [h0, ← h1]; exact e)
    · exact .inr (by rw [h0, ← h1]; exact e)
    · exact .inr (by rw [h0, ← h1, show S.F - (S.F - u) = u by omega]; exact e)
    · exact .inl (by rw [h0, ← h1]; exact e)

/-- a thin low colour `p` with a column `x` shared with another low colour `q` -/
theorem thinSetup (t : S.LargeAS l g) (two : S.TwoInputs g) (nc : S.NoCross)
    {p : Int} (th : S.Thin l g p) {x : Int} (hx : x ∈ g) (cx : S.Counted p x)
    {q : Int} (hql : q ∈ l) (hqp : q ≠ p) (cq : S.Counted q x) (hpl : p ∈ l) :
    ∃ a i j k p₀ r₀ : Int, ∃ y : Nat, Setup S a x i j k p₀ (S.F - p₀) r₀ (S.F - r₀) y ∧
      (p₀ = p ∨ p₀ = S.F - p) ∧ (r₀ = q ∨ r₀ = S.F - q) ∧
      S.degree l (atomOf a x i j k y) = 1 ∧ ¬ S.CenterAt (atomOf a x i j k y) := by
  have hpL : S.Low p := cx.1
  have hqL : S.Low q := cq.1
  obtain ⟨r₀, i, hr₀, ei⟩ := member_of cq
  unfold Low at hpL hqL
  obtain ⟨a, j, k, p₀, y, U, hp₀, d, n⟩ := thinSetupCore t two nc th hx cx ei (by omega) (by omega) hpl
    (fun d => absurd (numUnique t.complete.1 (show num l (fun r => S.Counted r x) ≤ 1 by unfold degree at d; omega) hql hpl cq cx) hqp)
  exact ⟨a, i, j, k, p₀, r₀, y, U, hp₀, hr₀, d, n⟩

theorem sub_len {d : List Int} (nd : g.Nodup) (dd : d.Nodup) (sub : ∀ z ∈ d, z ∈ g) :
    d.length ≤ g.length := by
  have e := numExact (l := g) (q := fun z => z ∈ d) (d := d) nd
    (fun z => ⟨fun h => ⟨sub z h, h⟩, fun h => h.2⟩) dd
  have := (numBounds g (fun z => z ∈ d)).2
  omega

theorem num_true (nd : l.Nodup) : num l (fun _ => True) = l.length :=
  numExact nd (fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩) nd

theorem exclFull {c y : Int} (e : S.exclusive113 c y) : ∃ g b, S.Entry g b y := by
  obtain ⟨_, ⟨r, h, _, er⟩, _⟩ := e
  exact ⟨r, h, er⟩

theorem exclSame' {c d y u h : Int} (e : S.exclusive113 c y) (hu : u = d ∨ u = S.F - d)
    (eh : S.Entry u h y) (cl : c + c ≤ S.F) (dl : d + d ≤ S.F) : d = c := by
  obtain ⟨_, _, only⟩ := e
  rcases only _ _ eh with e | e <;> rcases hu with rfl | rfl <;> omega

/-- a third colour `c ≤ F/2`, different from two low colours `p`, `q` -/
theorem thirdColour (t : S.LargeAS l g) {p q : Int} (hp : S.Low p) (hq : S.Low q) :
    ∃ c ∈ l, c + c ≤ S.F ∧ c ≠ p ∧ c ≠ q := by
  apply Classical.byContradiction
  intro hn
  have le := numAtMost (l := l) (q := fun _ => True) t.complete.1 [p, S.F - p, q, S.F - q] (by
    intro z hz _
    by_cases hlo : z + z ≤ S.F
    · have : z = p ∨ z = q := by
        apply Classical.byContradiction; intro h; simp only [not_or] at h
        exact hn ⟨z, hz, hlo, h.1, h.2⟩
      rcases this with rfl | rfl <;> simp
    · have hz' : S.F - z ∈ l := (t.complete.2 _).mpr (S.reflect t.asym ((t.complete.2 _).mp hz))
      have : S.F - z = p ∨ S.F - z = q := by
        apply Classical.byContradiction; intro h; simp only [not_or] at h
        exact hn ⟨S.F - z, hz', by omega, h.1, h.2⟩
      rcases this with h | h
      · simp; omega
      · simp; omega)
  rw [num_true t.complete.1] at le
  have := t.big
  simp at le; omega

/-- with a column shared by two low colours, at most one column is empty -/
theorem fourCols (t : S.LargeAS l g) (nc : S.NoCross) {p q p₀ r₀ a i x : Int}
    (hp : S.Low p) (hq : S.Low q) (hpl : p ∈ l) (hql : q ∈ l) (hqp : q ≠ p)
    (hp₀ : p₀ = p ∨ p₀ = S.F - p) (hr₀ : r₀ = q ∨ r₀ = S.F - q)
    (ea : S.Entry p₀ a x) (ei : S.Entry r₀ i x) :
    ∀ t1 t2, S.Atom t1 → S.Atom t2 → t1 ≠ t2 → (∃ g b, S.Entry g b t1) ∨ (∃ g b, S.Entry g b t2) := by
  intro t1 t2 a1 a2 n12
  apply Classical.byContradiction
  intro hn
  simp only [not_or, not_exists] at hn
  obtain ⟨c, hcl, hcF, hcp, hcq⟩ := thirdColour t hp hq
  obtain ⟨yp, myp, xp⟩ := (numPos t.nd).mp (S.owned120 t nc p hpl (by unfold Low at hp; omega))
  obtain ⟨yq, myq, xq⟩ := (numPos t.nd).mp (S.owned120 t nc q hql (by unfold Low at hq; omega))
  obtain ⟨yc, myc, xc⟩ := (numPos t.nd).mp (S.owned120 t nc c hcl hcF)
  unfold Low at hp hq
  have full : ∀ {d y}, S.exclusive113 d y → ∃ g b, S.Entry g b y := by
    intro d y e; exact exclFull e
  have nT : ∀ {y}, (∃ g b, S.Entry g b y) → y ≠ t1 ∧ y ≠ t2 := by
    rintro y ⟨u, b, e⟩
    exact ⟨fun h => hn.1 u b (h ▸ e), fun h => hn.2 u b (h ▸ e)⟩
  have nX : ∀ {d}, d + d ≤ S.F → ¬ S.exclusive113 d x := by
    intro d hd e
    have h1 := exclSame' e hp₀ ea hd (by omega)
    have h2 := exclSame' e hr₀ ei hd (by omega)
    exact hqp (h2.trans h1.symm)
  have dd : ∀ {d d' y y'}, S.exclusive113 d y → S.exclusive113 d' y' → d + d ≤ S.F → d' + d' ≤ S.F →
      d ≠ d' → y ≠ y' := by
    intro d d' y y' e e' hd hd' n h
    subst h
    obtain ⟨_, ⟨r, h, hr, er⟩, _⟩ := e
    exact n (exclSame' e' hr er hd' hd)
  have Xf : ∃ g b, S.Entry g b x := ⟨p₀, a, ea⟩
  have := sub_len (d := [yp, yq, yc, x, t1, t2]) t.nd (by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true]
    refine ⟨⟨dd xp xq (by omega) (by omega) (Ne.symm hqp), dd xp xc (by omega) hcF (Ne.symm hcp),
      fun h => nX (by omega) (h ▸ xp), (nT (full xp)).1, (nT (full xp)).2⟩,
      ⟨dd xq xc (by omega) hcF (Ne.symm hcq), fun h => nX (by omega) (h ▸ xq),
        (nT (full xq)).1, (nT (full xq)).2⟩,
      ⟨fun h => nX hcF (h ▸ xc), (nT (full xc)).1, (nT (full xc)).2⟩,
      ⟨(nT Xf).1, (nT Xf).2⟩, n12, fun h => h⟩)
    (by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact myp
      · exact myq
      · exact myc
      · exact (t.atoms _).mpr (col_atom ea)
      · exact (t.atoms _).mpr a1
      · exact (t.atoms _).mpr a2)
  rw [t.len] at this
  simp at this

/-- **Single stage for a thin colour**: a thin low colour with a column shared with another low
colour is a `Setup` whose table is refuted or a survivor (in one of the two `j/k` frames). -/
theorem thinSingle {G : List Group} {sv : List SKey} (hg : groupOK false G = true) (hR : AllRootsOK G sv)
    (t : S.LargeAS l g) (two : S.TwoInputs g) (nc : S.NoCross)
    {p : Int} (th : S.Thin l g p) {x : Int} (hx : x ∈ g) (cx : S.Counted p x)
    {q : Int} (hql : q ∈ l) (hqp : q ≠ p) (cq : S.Counted q x) (hpl : p ∈ l) :
    ∃ a i j k p₀ r₀ : Int, ∃ y : Nat, Setup S a x i j k p₀ (S.F - p₀) r₀ (S.F - r₀) y ∧
      (p₀ = p ∨ p₀ = S.F - p) ∧ (r₀ = q ∨ r₀ = S.F - q) ∧
      S.degree l (atomOf a x i j k y) = 1 ∧ ¬ S.CenterAt (atomOf a x i j k y) ∧
      (SurvIn S G sv a x i j k p₀ (S.F - p₀) r₀ (S.F - r₀) ∨
        SurvIn S G sv a x i k j p₀ (S.F - p₀) r₀ (S.F - r₀)) := by
  obtain ⟨a, i, j, k, p₀, r₀, y, U, hp₀, hr₀, d1, nc1⟩ := thinSetup t two nc th hx cx hql hqp cq hpl
  refine ⟨a, i, j, k, p₀, r₀, y, U, hp₀, hr₀, d1, nc1, U.single hg hR t.no ?_⟩
  exact fourCols t nc cx.1 cq.1 hpl hql hqp hp₀ hr₀ U.hpa U.hri

end P20.E138
