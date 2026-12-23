module

public import P20.LastCases.Bridge138
public import P20.LastCases.MidReal138

@[expose] public section

/-!
# E138N MidBridge138: the setting of `MN129`

Five colours: two low ones and the mid colour `f`, which has one mark `w` and one edge `x`.
A thin low colour `p` either sits on the edge `x` (then the two colours are neighbours), or its
edge is shared with the other low colour, which is then also the neighbour of `f` on `x`.
-/
namespace P20.E138
open P20 P20.NS P20.Chk202 P20.Builder202

variable {S : NS} {l g : List Int}

/-- three colours and a shared column: at most one empty column -/
theorem fourGen (t : S.LargeAS l g) (nc : S.NoCross) {c1 c2 c3 : Int}
    (h1 : c1 ∈ l) (h2 : c2 ∈ l) (h3 : c3 ∈ l) (l1 : c1 + c1 ≤ S.F) (l2 : c2 + c2 ≤ S.F) (l3 : c3 + c3 ≤ S.F)
    (n12 : c1 ≠ c2) (n13 : c1 ≠ c3) (n23 : c2 ≠ c3) {x u h v h' d d' : Int}
    (eu : S.Entry u h x) (hu : u = d ∨ u = S.F - d) (ld : d + d ≤ S.F)
    (ev : S.Entry v h' x) (hv : v = d' ∨ v = S.F - d') (ld' : d' + d' ≤ S.F) (ndd : d ≠ d') :
    ∀ t1 t2, S.Atom t1 → S.Atom t2 → t1 ≠ t2 → (∃ g b, S.Entry g b t1) ∨ (∃ g b, S.Entry g b t2) := by
  intro t1 t2 a1 a2 nt
  apply Classical.byContradiction
  intro hn
  simp only [not_or, not_exists] at hn
  obtain ⟨y1, m1, x1⟩ := (numPos t.nd).mp (S.owned120 t nc c1 h1 l1)
  obtain ⟨y2, m2, x2⟩ := (numPos t.nd).mp (S.owned120 t nc c2 h2 l2)
  obtain ⟨y3, m3, x3⟩ := (numPos t.nd).mp (S.owned120 t nc c3 h3 l3)
  have nT : ∀ {y}, (∃ g b, S.Entry g b y) → y ≠ t1 ∧ y ≠ t2 := by
    rintro y ⟨u, b, e⟩
    exact ⟨fun h => hn.1 u b (h ▸ e), fun h => hn.2 u b (h ▸ e)⟩
  have nX : ∀ {c}, c + c ≤ S.F → ¬ S.exclusive113 c x := by
    intro c hc e
    exact ndd ((exclSame' e hu eu hc ld).trans (exclSame' e hv ev hc ld').symm)
  have dd : ∀ {c c' y y'}, S.exclusive113 c y → S.exclusive113 c' y' → c + c ≤ S.F → c' + c' ≤ S.F →
      c ≠ c' → y ≠ y' := by
    intro c c' y y' e e' hc hc' n h
    subst h
    obtain ⟨_, ⟨r, h, hr, er⟩, _⟩ := e
    exact n (exclSame' e' hr er hc' hc)
  have := sub_len (d := [y1, y2, y3, x, t1, t2]) t.nd (by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    refine ⟨⟨dd x1 x2 l1 l2 n12, dd x1 x3 l1 l3 n13, fun h => nX l1 (h ▸ x1), (nT (exclFull x1)).1, (nT (exclFull x1)).2⟩,
      ⟨dd x2 x3 l2 l3 n23, fun h => nX l2 (h ▸ x2), (nT (exclFull x2)).1, (nT (exclFull x2)).2⟩,
      ⟨fun h => nX l3 (h ▸ x3), (nT (exclFull x3)).1, (nT (exclFull x3)).2⟩,
      ⟨(nT ⟨u, h, eu⟩).1, (nT ⟨u, h, eu⟩).2⟩, nt, fun h => h⟩)
    (by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact m1
      · exact m2
      · exact m3
      · exact (t.atoms _).mpr (col_atom eu)
      · exact (t.atoms _).mpr a1
      · exact (t.atoms _).mpr a2)
  rw [t.len] at this
  simp at this

/-- the mid colour's columns: the edge `x` and the mark `w` -/
structure MidCols (S : NS) (l g : List Int) (f x w : Int) : Prop where
  hf : S.P f
  mid : f + f = S.F
  xg : x ∈ g
  wg : w ∈ g
  xw : x ≠ w
  ex : ∃ h, S.Entry f h x
  ew : ∃ h, S.Entry f h w
  dw : ∀ c ∈ l, ¬ S.Counted c w
  only : ∀ h z, S.Entry f h z → z = x ∨ z = w
  nb : ∃ c ∈ l, S.Counted c x

theorem midCols (t : S.LargeAS l g) (hm : num g (S.mark l) = 1) (hc : num g S.CenterAt = 2) (he : S.edge l) :
    ∃ f x w, MidCols S l g f x w := by
  obtain ⟨x, xa, ⟨f, h, hfm, ef⟩, hd⟩ := he
  obtain ⟨w, wg, ⟨f', h', hfm', ef'⟩, dw⟩ := (numPos (w := S.mark l) t.nd).mp (by omega)
  have hff : f' = f := by unfold Mid at hfm hfm'; omega
  subst hff
  obtain ⟨c, hcl, hcx⟩ := (numPos t.complete.1).mp hd
  have xg := (t.atoms x).mpr xa
  have dw' : ∀ c ∈ l, ¬ S.Counted c w := by
    intro c hc h
    have : 0 < num l (fun p => S.Counted p w) := (numPos t.complete.1).mpr ⟨c, hc, h⟩
    unfold degree at dw; omega
  have xw : x ≠ w := fun h => dw' c hcl (h ▸ hcx)
  refine ⟨f', x, w, ef.1, hfm, xg, wg, xw, ⟨h, ef⟩, ⟨h', ef'⟩, dw', ?_, c, hcl, hcx⟩
  intro h0 z e
  apply Classical.byContradiction
  intro hn
  simp only [not_or] at hn
  have := num_three (q := S.CenterAt) t.nd xg wg ((t.atoms z).mpr (col_atom e)) ⟨f', h, hfm, ef⟩ ⟨f', h', hfm', ef'⟩
    ⟨f', h0, hfm, e⟩ xw (Ne.symm hn.1) (Ne.symm hn.2)
  omega

/-- with five colours there are only two low ones -/
theorem two_low (t : S.LargeAS l g) (h5 : l.length = 5) {f : Int} (hf : S.P f) (hff : f + f = S.F)
    {p q c : Int} (hp : p ∈ l) (hq : q ∈ l) (hc : c ∈ l) (lp : S.Low p) (lq : S.Low q) (lc : S.Low c)
    (npq : p ≠ q) (npc : p ≠ c) : c = q := by
  apply Classical.byContradiction
  intro n
  have h3 := num_three (q := S.Low) t.complete.1 hp hq hc lp lq lc npq npc (Ne.symm n)
  have ho := S.orbitCount t.asym t.complete
  have h1 : 0 < num l S.Mid := (numPos t.complete.1).mpr ⟨f, (t.complete.2 f).mpr hf, hff⟩
  omega

/-- the mid setup, with a chosen neighbour entry on the edge -/
theorem MidCols.setup (t : S.LargeAS l g) (two : S.TwoInputs g) (nc : S.NoCross) {f x w : Int}
    (C : MidCols S l g f x w) {c r i : Int} (lc : S.Low c) (hr : r = c ∨ r = S.F - c) (ei : S.Entry r i x)
    (hfour : ∀ t1 t2, S.Atom t1 → S.Atom t2 → t1 ≠ t2 → (∃ g b, S.Entry g b t1) ∨ (∃ g b, S.Entry g b t2)) :
    ∃ a j k : Int, ∃ y : Nat, MidSetup S a x i j k f r y ∧ atomOf a x i j k y = w := by
  obtain ⟨a, ea⟩ := C.ex
  have xa := (t.atoms x).mp C.xg
  have hrf : r ≠ f := by have := C.mid; unfold Low at lc; omega
  have hai : a ≠ i := by
    rintro rfl; have := S.sameColumn xa ea ei; omega
  obtain ⟨j, k, fr⟩ := frameOf t ea.2.1 xa ei.2.1 (input_ne_col ea) hai (input_ne_col ei).symm
  obtain ⟨y, hy5, hy1, hyw⟩ := pickY fr ((t.atoms w).mp C.wg) (Ne.symm C.xw)
  refine ⟨a, j, k, y, ⟨t.asym, fr, C.hf, C.mid, ei.1, ea, ei, hrf, two_of t two, hy5, hy1, ?_, ?_, ?_, nc, t.no,
    fun z1 z2 h1 h2 ne => hfour _ _ (atomOf_atom fr z1 h1) (atomOf_atom fr z2 h2)
      (fun e => ne (atomOf_inj fr h1 h2 e))⟩, hyw⟩
  · rw [hyw]; exact C.only
  · intro u h e
    rw [hyw] at e
    have Pu : S.P u := e.1
    have m := C.mid
    apply Classical.byContradiction
    intro nu
    by_cases hlow : u + u < S.F
    · exact C.dw u ((t.complete.2 u).mpr Pu) (counted_of hlow (.inl rfl) e)
    · exact C.dw (S.F - u) ((t.complete.2 _).mpr (S.reflect t.asym Pu))
        (counted_of (show S.F - u + (S.F - u) < S.F by omega) (.inr (by omega)) e)
  · rw [hyw]; exact C.ew

/-- the columns of a thin colour: a stamp `v` and a shared column -/
theorem thin_cols (t : S.LargeAS l g) {p : Int} (th : S.Thin l g p) :
    ∃ v ∈ g, S.Counted p v ∧ S.degree l v = 1 ∧ ¬ S.CenterAt v ∧
      ∃ z ∈ g, z ≠ v ∧ S.Counted p z ∧ (S.degree l z ≠ 1 ∨ S.CenterAt z) := by
  let Q := fun z => S.Counted p z ∧ S.degree l z = 1 ∧ ¬ S.CenterAt z
  have h1 : num g Q = 1 := by have := th.2; unfold stamps at this; exact this
  obtain ⟨v, hv, cv, dv, nv⟩ := (numPos (w := Q) t.nd).mp (by omega)
  refine ⟨v, hv, cv, dv, nv, ?_⟩
  apply Classical.byContradiction
  intro hn
  have : num g (S.Counted p) ≤ num g Q := numMono (fun z hz hc => by
    apply Classical.byContradiction
    intro hq
    have hdq : S.degree l z ≠ 1 ∨ S.CenterAt z := by
      by_cases hd : S.degree l z = 1
      · right; apply Classical.byContradiction; intro hcz; exact hq ⟨hc, hd, hcz⟩
      · exact .inl hd
    exact hn ⟨z, hz, fun e => by subst e; exact hq ⟨cv, dv, nv⟩, hc, hdq⟩)
  have h2 := th.1; unfold seen at h2; omega

end P20.E138
