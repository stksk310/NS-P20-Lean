module

public import P20.LastCases.NN138
public import P20.LastCases.MidBridge138
public import P20.LastCases.MidCert138

@[expose] public section

/-!
# E138N MN138: `MN129` from the single-colour, mid-colour and pair-stage finite checks
-/
namespace P20.E138
open P20 P20.NS P20.Chk202 P20.Builder202

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000

/-- the ten-cell form of the open mid families -/
def survM : List SKey := midReps.map fun e => (e.1 ++ e.1, dupSp e.2.1, e.2.2 ++ e.2.2)

/-- the thin colour next to the mid colour: its neighbour may be the midpoint -/
def survB : List SKey := survO ++ surv2

/-- pair-stage coverage with a mid first colour; the families of `surv2` occur on the same edge only -/
def MNCov : Prop :=
  ∀ e ∈ survM, ∀ e' ∈ survB, ∀ pm ∈ perms120,
    (samePerms.contains pm = true ∨ (e' ∈ survO ∧ pairCond e.1 e'.1 e.2.2 e'.2.2 pm = true)) →
    (∃ st, checkPairCase e.2.2 e'.2.2 pm true (samePerms.contains pm) none st = true) ∨
    (samePerms.contains pm = true ∧ ∀ c < 5, ∀ t < 5, c ≠ t →
      (∀ d < 10, maskSingle (getAtD e.1 d 0) ≠ some c) →
      (∀ d < 10, maskSingle (getAtD (translateMasks10 e'.1 pm) d 0) ≠ some c) →
      ∃ st, checkPairCase e.2.2 e'.2.2 pm true true (some (c, t)) st = true)

theorem survMU : ∀ e ∈ survM, ∀ c < 10, wordsUnion (getAtD e.2.2 c []) = getAtD e.1 c 0 := by decide +kernel
theorem survMS : ∀ e ∈ survM, ∀ c < 10, 2 ≤ (getAtD e.2.2 c []).length →
    maskPop (wordsUnion (getAtD e.2.2 c [])) = 2 →
    ∀ z < 5, hasBit (wordsUnion (getAtD e.2.2 c [])) z = true → bitOf z ∈ getAtD e.2.2 c [] := by
  decide +kernel
theorem survBU : ∀ e ∈ survB, ∀ c < 10, wordsUnion (getAtD e.2.2 c []) = getAtD e.1 c 0 := by decide +kernel
theorem survBS : ∀ e ∈ survB, ∀ c < 10, 2 ≤ (getAtD e.2.2 c []).length →
    maskPop (wordsUnion (getAtD e.2.2 c [])) = 2 →
    ∀ z < 5, hasBit (wordsUnion (getAtD e.2.2 c [])) z = true → bitOf z ∈ getAtD e.2.2 c [] := by
  decide +kernel

/-- the certificates that need stage 2 belong to `surv2` -/
def two2B (G : List Group) : Bool :=
  G.all fun e => e.2.all fun c => !(c.2.2.1 == 2) || surv2.contains (e.1, c.1, c.2.1)

theorem two2_sound {G : List Group} (h : two2B G = true) {e : SKey} (hl : lookupS G e.1 e.2.1 e.2.2 = some 2) :
    e ∈ surv2 := by
  unfold lookupS at hl
  split at hl
  · cases hl
  · rename_i g hg
    have ht : g.1 = e.1 := by simpa using List.find?_some hg
    obtain ⟨c, hc, h2⟩ := Option.map_eq_some_iff.mp hl
    have hck := List.find?_some hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hck
    have := List.all_eq_true.mp (List.all_eq_true.mp h g (List.mem_of_find?_eq_some hg)) c (List.mem_of_find?_eq_some hc)
    rw [h2, ht, hck.1, hck.2] at this
    exact List.contains_iff_mem.mp (by simpa using this)

variable {S : NS} {l g : List Int}

/-- a single letter of the realized mid table is the edge or the mark -/
theorem mid_col {a x i j k f r : Int} {y : Nat} (U : MidSetup S a x i j k f r y)
    {tab : List Nat} {sp : Nat} {ws : List (List Nat)} {st : Nat} {mid : Bool}
    (R : SingleRealized S a x i j k f f r (S.F - r) tab sp ws st mid) {c z : Nat} (hc : c < 10)
    (hsg : maskSingle (getAtD tab c 0) = some z) :
    atomOf a x i j k z = x ∨ atomOf a x i j k z = atomOf a x i j k y := by
  obtain ⟨_, e⟩ := R.entry_of_single hc hsg
  rcases pf4_pq f f r (S.F - r) hc with h | h <;> rw [h] at e <;> exact U.cols _ _ e

/-- the pair stage of the mid colour and a thin colour with realized families -/
theorem mnCore (hP : MNCov) (t : S.LargeAS l g) (nc : S.NoCross) {p q f w : Int} (hql : q ∈ l) (lp : S.Low p)
    (lq : S.Low q) (hne : p ≠ q)
    {a x i j k rA : Int} {y : Nat} (UA : MidSetup S a x i j k f rA y) (hw : atomOf a x i j k y = w)
    {e : SKey} (he : e ∈ survM) (RA : SingleRealized S a x i j k f f rA (S.F - rA) e.1 e.2.1 e.2.2 1 true)
    {a' x' i' j' k' pB rB : Int} {y' : Nat} (UB : Setup S a' x' i' j' k' pB (S.F - pB) rB (S.F - rB) y')
    (hpB : pB = p ∨ pB = S.F - p) {e' : SKey} (he' : e' ∈ survB)
    (RB : SingleRealized S a' x' i' j' k' pB (S.F - pB) rB (S.F - rB) e'.1 e'.2.1 e'.2.2 1 false)
    (hsame : x' = x → a' = i ∧ i' = a ∧ pB = rA)
    (hdiff : x' ≠ x → e' ∈ survO ∧ (rB = rA ∨ rB = S.F - rA)) : False := by
  have hff := UA.hff
  unfold Low at lp lq
  have npf : pB ≠ f := by omega
  have nqf : S.F - pB ≠ f := by omega
  have hUA := survMU _ he; have hSA := survMS _ he
  have hUB := survBU _ he'; have hSB := survBS _ he'
  by_cases hx : x' = x
  · -- same edge
    obtain ⟨rfl, rfl, hpr⟩ := hsame hx
    subst hx
    obtain ⟨pm, hpm, hfr⟩ := frame_same UA.fr UB.fr
    have hpm' := same_in pm hpm
    have hse : samePerms.contains pm = true := by simp [List.contains_iff_mem, hpm]
    have hedge : f + i' = pB + a' := by rw [hpr]; exact RA.edgeEq.1
    rcases hP e he e' he' pm hpm' (.inl hse) with ⟨st, hst⟩ | ⟨_, htail⟩
    · rw [hse] at hst
      exact checkPairCase_sound (pairReal RA RB hpm' hfr hUA hUB hSA hSB true (fun _ => hedge) RA.hp RA.hq
        RA.hpq none (fun _ _ h => by cases h)) hst
    · -- the exclusive column of the other low colour
      obtain ⟨z, hzg, hxz⟩ := (numPos t.nd).mp (S.owned120 t nc q hql (by omega))
      obtain ⟨_, ⟨u, h, hu, eu⟩, only⟩ := hxz
      have hzA := (t.atoms z).mp hzg
      obtain ⟨cE, hcE, ecE⟩ := atomOf_surj UA.fr hzA
      obtain ⟨tE, htE, etE⟩ := atomOf_surj UA.fr eu.2.1
      have hcolB : ∀ {w}, (w = pB ∨ w = S.F - pB) → w ≠ q ∧ w ≠ S.F - q := by
        intro w hw; rcases hw with rfl | rfl <;> rcases hpB with rfl | rfl <;> omega
      have nA : ∀ d < 10, maskSingle (getAtD e.1 d 0) ≠ some cE := by
        intro d hd hsg
        rcases mid_col UA RA hd hsg with e | e
        · rw [ecE] at e; subst e
          rcases only _ _ UA.hpa with h1 | h1 <;> omega
        · rw [ecE] at e
          have := UA.stampY u h (e ▸ eu)
          rcases hu with h2 | h2 <;> omega
      have nB : ∀ d < 10, maskSingle (getAtD (translateMasks10 e'.1 pm) d 0) ≠ some cE := by
        intro d hd hsg
        have inv := perm_inv pm hpm'
        rw [translateM_cell _ _ hd] at hsg
        have hcB : 5 * (d / 5) + invPerm pm (d % 5) < 10 := by have := (inv (d % 5) (by omega)).1; omega
        have hb := map_eq_bit hpm' (RB.htabLt _ hcB) hcE (maskSingle_some hsg).2.1
        have hsg' := single_bit (inv cE hcE).1; rw [← hb] at hsg'
        have cB := single_col UB RB hcB hsg'
        rw [hfr _ (inv cE hcE).1, (inv cE hcE).2.1, ecE] at cB
        rcases cB with e | e
        · subst e
          rcases only _ _ UB.hpa with h1 | h1
          · exact (hcolB (.inl rfl)).1 h1
          · exact (hcolB (.inl rfl)).2 h1
        · rcases UB.stampY u h (e ▸ eu) with h1 | h1 <;> rcases hu with h2 | h2
          · exact (hcolB (.inl h1)).1 h2
          · exact (hcolB (.inl h1)).2 h2
          · exact (hcolB (.inr h1)).1 h2
          · exact (hcolB (.inr h1)).2 h2
      have nct : cE ≠ tE := fun e => input_ne_col eu (by rw [← etE, ← ecE, e])
      obtain ⟨st, hst⟩ := htail cE hcE tE htE nct nA nB
      have Pu : S.P u := eu.1
      exact checkPairCase_sound (pairReal RA RB hpm' hfr hUA hUB hSA hSB true (fun _ => hedge) Pu
        (S.reflect t.asym Pu) (by omega) (some (cE, tE))
        (fun c' t' h => by
          cases h
          exact ⟨rfl, hcE, htE, nct, by rw [etE, ecE]; exact eu⟩)) hst
  · -- different edges
    obtain ⟨heO, hC⟩ := hdiff hx
    obtain ⟨pm, hpm, hfr⟩ := frames_perm UA.fr UB.fr
    have h1 : getAtD pm 1 9 ≠ 1 := fun e => hx (by have := hfr 1 (by omega); rw [e] at this; exact this)
    have hd : diffOK e.1 e'.1 pm = true := by
      unfold diffOK
      simp only [List.all_eq_true]
      intro u hu v hv
      apply bne_iff_ne.mpr
      intro hvu
      obtain ⟨c, hc, hsu⟩ := mem_singlesL hu
      obtain ⟨d, hd, hsv⟩ := mem_singlesL hv
      have cA := mid_col UA RA hc hsu
      have cB := single_col UB RB hd hsv
      have hv5 := (maskSingle_some hsv).1
      rw [hfr _ hv5, hvu] at cB
      rcases cA with eA | eA <;> rcases cB with eB | eB
      · exact hx (eB.symm.trans eA)
      · rcases UB.stampY _ _ (by rw [← eB, eA]; exact UA.hpa) with e | e <;> omega
      · exact npf (UA.stampY _ _ (by rw [← eA, eB]; exact UB.hpa))
      · obtain ⟨h, e⟩ := UA.markEx
        rcases UB.stampY _ _ (by rw [← eB, eA]; exact e) with e | e <;> omega
    have hns : samePerms.contains pm = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact h1 (same_one pm (List.contains_iff_mem.mp h))
    have hb := bnd_sound RA RB hpm hfr hUA hUB (by omega) (by omega) hC
    have hc : pairCond e.1 e'.1 e.2.2 e'.2.2 pm = true := by
      unfold pairCond; rw [hns, hd, hb]; simp [h1]
    rcases hP e he e' he' pm hpm (.inr ⟨heO, hc⟩) with ⟨st, hst⟩ | ⟨h, _⟩
    · rw [hns] at hst
      exact checkPairCase_sound (pairReal RA RB hpm hfr hUA hUB hSA hSB false (fun h => by cases h) RA.hp RA.hq
        RA.hpq none (fun _ _ h => by cases h)) hst
    · rw [hns] at h; cases h

/-- **MN**: with five colours and a one-mark-one-edge midpoint, no low colour is thin -/
theorem mn138 {G : List Group} (hg : groupOK false G = true) (hR : AllRootsOK G survO) (h2 : two2B G = true)
    (hM : MidCov) (hP : MNCov) : MN129 := by
  intro S l g t _ nc two h5 hm hc he p hpl lp thp
  obtain ⟨f, x, w, C⟩ := midCols t hm hc he
  have hfl : f ∈ l := (t.complete.2 f).mpr C.hf
  have hff := C.mid
  -- the other low colour
  obtain ⟨q, hql, hqF, hqp, hqf⟩ : ∃ q ∈ l, S.Low q ∧ q ≠ p ∧ q ≠ f := by
    apply Classical.byContradiction
    intro hn
    have hu : num l S.Low ≤ [p].length := numAtMost t.complete.1 [p] (by
      intro z hz lz
      by_cases h : z = p
      · simp [h]
      · exact absurd ⟨z, hz, lz, h, by unfold Low at lz; omega⟩ hn)
    have ho := S.orbitCount t.asym t.complete
    have hmid : num l S.Mid ≤ [f].length := numAtMost t.complete.1 [f] (by
      intro z _ hz; unfold Mid at hz; simp; omega)
    simp at hu hmid; omega
  have hff' : f + f ≤ S.F := by omega
  have lp' := lp; have lq' := hqF
  unfold Low at lp' lq'
  obtain ⟨af, eaf⟩ := C.ex
  by_cases hpx : S.Counted p x
  · -- both colours on the edge `x`
    obtain ⟨r, i, hr, ei⟩ := member_of hpx
    have four := fourGen t nc hpl hql hfl (by omega) (by omega) hff' (Ne.symm hqp) (by omega) hqf eaf
      (.inl rfl : f = f ∨ f = S.F - f) hff' ei hr (by omega) (by omega)
    obtain ⟨a, j, k, y, U, hyw⟩ := C.setup t two nc lp hr ei four
    obtain ⟨j', k', y', UA, hyw', e, heR, RA⟩ := U.repFam hM (by omega)
    obtain ⟨a', j₂, k₂, p₀, y₂, UB, hp₀, _, _⟩ := thinSetupCore t two nc thp C.xg hpx U.hpa (by omega) (by omega) hpl
      (fun _ => ⟨f, a, C.mid, U.hpa⟩)
    have key : ∀ {j₂ k₂ y₂}, Setup S a' x a j₂ k₂ p₀ (S.F - p₀) f (S.F - f) y₂ →
        SurvIn S G survO a' x a j₂ k₂ p₀ (S.F - p₀) f (S.F - f) → False := by
      intro j₂ k₂ y₂ UB hS
      obtain ⟨e', he', RB⟩ := UB.survReal t.no four hS
      have hsB : e' ∈ survB := by
        rcases he' with h | ⟨h, _⟩
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (two2_sound h2 h)
      have xa := U.fr.hx
      have hf2 := U.two _ _ _ _ _ _ _ xa U.hpa U.hri UB.hpa
      have s1 := S.sameColumn xa U.hpa UB.hpa
      have s2 := S.sameColumn xa U.hpa U.hri
      have nai : a ≠ i := fun h => U.hrf (by omega)
      have hai : a' = i := by
        rcases hf2 with h | h | h
        · exact absurd h nai
        · exact absurd (show p₀ = f by omega) (by omega)
        · exact h.symm
      exact mnCore hP t nc hql lp hqF (Ne.symm hqp) UA (hyw'.trans hyw) (List.mem_map.mpr ⟨e, heR, rfl⟩) RA UB hp₀ hsB RB
        (fun _ => ⟨hai, rfl, by omega⟩) (fun h => absurd rfl h)
    rcases UB.single hg hR t.no four with h | h
    · exact key UB h
    · exact key UB.swap h
  · -- the edge of `p` is shared with `q`, which is also on `x`
    obtain ⟨c, hcl, hcx⟩ := C.nb
    have hcq : c = q := two_low t h5 C.hf C.mid hpl hql hcl lp hqF hcx.1 (Ne.symm hqp) (fun h => hpx (h ▸ hcx))
    subst hcq
    obtain ⟨r, i, hr, ei⟩ := member_of hcx
    have four := fourGen t nc hpl hql hfl (by omega) (by omega) hff' (Ne.symm hqp) (by omega) hqf eaf
      (.inl rfl : f = f ∨ f = S.F - f) hff' ei hr (by omega) (by omega)
    obtain ⟨a, j, k, y, U, hyw⟩ := C.setup t two nc hqF hr ei four
    obtain ⟨j', k', y', UA, hyw', e, heR, RA⟩ := U.repFam hM (by omega)
    obtain ⟨v, _, _, _, _, z, hzg, _, cz, hz⟩ := thin_cols t thp
    have hzx : z ≠ x := fun h => hpx (h ▸ cz)
    have hzc : ¬ S.CenterAt z := by
      rintro ⟨f', h, hm', e'⟩
      have : f' = f := by unfold Mid at hm'; omega
      subst this
      rcases C.only _ _ e' with h | h
      · exact hzx h
      · exact C.dw p hpl (h ▸ cz)
    have hd1 : S.degree l z ≠ 1 := by rcases hz with h | h; exact h; exact absurd h hzc
    have hqz : S.Counted c z := by
      apply Classical.byContradiction
      intro hn
      have hle : num l (fun u => S.Counted u z) ≤ [p].length := numAtMost t.complete.1 [p] (by
        intro u hu cu
        by_cases h : u = p
        · simp [h]
        · have := two_low t h5 C.hf C.mid hpl hql hu lp hqF cu.1 (Ne.symm hqp) (Ne.symm h)
          exact absurd (this ▸ cu) hn)
      have h0 : 0 < num l (fun u => S.Counted u z) := (numPos t.complete.1).mpr ⟨p, hpl, cz⟩
      unfold degree at hd1
      simp at hle; omega
    obtain ⟨a', i', j₂, k₂, p₀, r₀, y₂, UB, hp₀, hr₀, e', he', RB⟩ := thinSR hg hR t two nc thp hzg cz hql hqp hqz hpl
    exact mnCore hP t nc hql lp hqF (Ne.symm hqp) UA (hyw'.trans hyw) (List.mem_map.mpr ⟨e, heR, rfl⟩) RA UB hp₀
      (List.mem_append_left _ he') RB (fun h => absurd h hzx)
      (fun _ => ⟨he', by rcases hr with h | h <;> rcases hr₀ with h' | h' <;> omega⟩)

end P20.E138
