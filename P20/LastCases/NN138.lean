module

public import P20.LastCases.NNPair138
public import P20.LastCases.Central138

@[expose] public section

/-!
# E138N NN138: `NN129` from the single-colour and pair-stage finite checks
-/
namespace P20.E138
open P20 P20.NS P20.Chk202 P20.Builder202

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000

/-- pair-stage coverage: every pair case has a certificate, or (same edge) every placement of a
third colour's exclusive column has one -/
def PairCov : Prop :=
  ∀ n < survO.length, ∀ b < survO.length, n ≤ b → ∀ pm ∈ perms120,
    pairCond (survO.getD n default).1 (survO.getD b default).1 (survO.getD n default).2.2
      (survO.getD b default).2.2 pm = true →
    (∃ st, checkPairCase (survO.getD n default).2.2 (survO.getD b default).2.2 pm false
      (samePerms.contains pm) none st = true) ∨
    (samePerms.contains pm = true ∧ ∀ c < 5, ∀ t < 5, c ≠ t →
      (∀ d < 10, maskSingle (getAtD (survO.getD n default).1 d 0) ≠ some c) →
      (∀ d < 10, maskSingle (getAtD (translateMasks10 (survO.getD b default).1 pm) d 0) ≠ some c) →
      ∃ st, checkPairCase (survO.getD n default).2.2 (survO.getD b default).2.2 pm false true
        (some (c, t)) st = true)

theorem getD_eq {n : Nat} (hn : n < survO.length) : survO.getD n default = survO[n] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]

theorem same_one : ∀ pm ∈ samePerms, getAtD pm 1 9 = 1 := by decide
theorem same_in : ∀ pm ∈ samePerms, pm ∈ perms120 := by decide

variable {S : NS} {l g : List Int}

/-- a thin colour with a low neighbour: a realized survivor in some frame -/
theorem thinSR {G : List Group} (hg : groupOK false G = true) (hR : AllRootsOK G survO)
    (t : S.LargeAS l g) (two : S.TwoInputs g) (nc : S.NoCross)
    {p : Int} (th : S.Thin l g p) {x : Int} (hx : x ∈ g) (cx : S.Counted p x)
    {q : Int} (hql : q ∈ l) (hqp : q ≠ p) (cq : S.Counted q x) (hpl : p ∈ l) :
    ∃ a i j k p₀ r₀ : Int, ∃ y : Nat, Setup S a x i j k p₀ (S.F - p₀) r₀ (S.F - r₀) y ∧
      (p₀ = p ∨ p₀ = S.F - p) ∧ (r₀ = q ∨ r₀ = S.F - q) ∧
      ∃ e ∈ survO, SingleRealized S a x i j k p₀ (S.F - p₀) r₀ (S.F - r₀) e.1 e.2.1 e.2.2 1 false := by
  obtain ⟨a, i, j, k, p₀, r₀, y, U, hp₀, hr₀, _, _, hS⟩ := thinSingle hg hR t two nc th hx cx hql hqp cq hpl
  have hrs : r₀ ≠ S.F - r₀ := by have := cq.1; unfold Low at this; omega
  have hfour := fourCols t nc cx.1 cq.1 hpl hql hqp hp₀ hr₀ U.hpa U.hri
  rcases hS with hS | hS
  · exact ⟨a, i, j, k, p₀, r₀, y, U, hp₀, hr₀, U.survSR hrs t.no hfour hS⟩
  · exact ⟨a, i, k, j, p₀, r₀, sw y, U.swap, hp₀, hr₀, U.swap.survSR hrs t.no hfour hS⟩

/-- the pair stage for two realized survivors, the first one of smaller index -/
theorem nnCore (hP : PairCov) (t : S.LargeAS l g) (nc : S.NoCross) {p q : Int} (lp : S.Low p) (lq : S.Low q)
    (hne : p ≠ q)
    {a x i j k pA rA : Int} {y : Nat} (UA : Setup S a x i j k pA (S.F - pA) rA (S.F - rA) y)
    (hpA : pA = p ∨ pA = S.F - p) {n : Nat} (hn : n < survO.length)
    (RA : SingleRealized S a x i j k pA (S.F - pA) rA (S.F - rA) survO[n].1 survO[n].2.1 survO[n].2.2 1 false)
    {a' x' i' j' k' pB rB : Int} {y' : Nat} (UB : Setup S a' x' i' j' k' pB (S.F - pB) rB (S.F - rB) y')
    (hpB : pB = q ∨ pB = S.F - q) {b : Nat} (hb : b < survO.length)
    (RB : SingleRealized S a' x' i' j' k' pB (S.F - pB) rB (S.F - rB) survO[b].1 survO[b].2.1 survO[b].2.2 1 false)
    (hnb : n ≤ b) (hC : x' ≠ x → rB = rA ∨ rB = S.F - rA) : False := by
  have hP' := hP n hn b hb hnb
  rw [getD_eq hn, getD_eq hb] at hP'
  unfold Low at lp lq
  have n1 : pB ≠ pA := by omega
  have n2 : pB ≠ S.F - pA := by omega
  have hUA := survU _ (List.getElem_mem hn); have hSA := survS _ (List.getElem_mem hn)
  have hUB := survU _ (List.getElem_mem hb); have hSB := survS _ (List.getElem_mem hb)
  by_cases hx : x' = x
  · -- same edge
    obtain ⟨hpr, pm, hpm, hfr⟩ := same_frame UA UB hx n1 n2
    have hpm' := same_in pm hpm
    subst hx
    have hc : pairCond survO[n].1 survO[b].1 survO[n].2.2 survO[b].2.2 pm = true := by
      unfold pairCond; simp [List.contains_iff_mem, hpm]
    have hse : samePerms.contains pm = true := by simp [List.contains_iff_mem, hpm]
    have hedge : pA + a = pB + i := by rw [hpr]; exact (RA.edgeEq).1
    rcases hP' pm hpm' hc with ⟨st, hst⟩ | ⟨_, htail⟩
    · rw [hse] at hst
      exact checkPairCase_sound (pairReal RA RB hpm' hfr hUA hUB hSA hSB true (fun _ => hedge) RA.hp RA.hq
        RA.hpq none (fun _ _ h => by cases h)) hst
    · -- a third colour's exclusive column
      obtain ⟨c, hcl, hcF, hcp, hcq⟩ := thirdColour t lp lq
      obtain ⟨z, hzg, hxz⟩ := (numPos t.nd).mp (S.owned120 t nc c hcl hcF)
      obtain ⟨_, ⟨u, h, hu, eu⟩, only⟩ := hxz
      have hzA := (t.atoms z).mp hzg
      obtain ⟨cE, hcE, ecE⟩ := atomOf_surj UA.fr hzA
      obtain ⟨tE, htE, etE⟩ := atomOf_surj UA.fr eu.2.1
      have hcolA : ∀ {w}, (w = pA ∨ w = S.F - pA) → w ≠ c ∧ w ≠ S.F - c := by
        intro w hw; rcases hw with rfl | rfl <;> rcases hpA with rfl | rfl <;> omega
      have hcolB : ∀ {w}, (w = pB ∨ w = S.F - pB) → w ≠ c ∧ w ≠ S.F - c := by
        intro w hw; rcases hw with rfl | rfl <;> rcases hpB with rfl | rfl <;> omega
      have nA : ∀ d < 10, maskSingle (getAtD survO[n].1 d 0) ≠ some cE := by
        intro d hd hsg
        rcases single_col UA RA hd hsg with e | e
        · rw [ecE] at e; subst e
          rcases only _ _ UA.hpa with h1 | h1
          · exact (hcolA (.inl rfl)).1 h1
          · exact (hcolA (.inl rfl)).2 h1
        · rw [ecE] at e
          rcases UA.stampY u h (e ▸ eu) with h1 | h1 <;> rcases hu with h2 | h2
          · exact (hcolA (.inl h1)).1 h2
          · exact (hcolA (.inl h1)).2 h2
          · exact (hcolA (.inr h1)).1 h2
          · exact (hcolA (.inr h1)).2 h2
      have nB : ∀ d < 10, maskSingle (getAtD (translateMasks10 survO[b].1 pm) d 0) ≠ some cE := by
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
    obtain ⟨pm, hpm, hfr⟩ := frames_perm UA.fr UB.fr
    obtain ⟨h1, hd⟩ := diff_cond UA UB RA RB hpm hfr hx n1 n2
    have hns : samePerms.contains pm = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact h1 (same_one pm (List.contains_iff_mem.mp h))
    have hb := bnd_sound RA RB hpm hfr hUA hUB (by omega) (by omega) (hC hx)
    have hc : pairCond survO[n].1 survO[b].1 survO[n].2.2 survO[b].2.2 pm = true := by
      unfold pairCond; rw [hns, hd, hb]; simp [h1]
    rcases hP' pm hpm hc with ⟨st, hst⟩ | ⟨h, _⟩
    · rw [hns] at hst
      exact checkPairCase_sound (pairReal RA RB hpm hfr hUA hUB hSA hSB false (fun h => by cases h) RA.hp RA.hq
        RA.hpq none (fun _ _ h => by cases h)) hst
    · rw [hns] at h; cases h


/-- **NN**: two thin colours with low neighbours coincide -/
theorem nn138 {G : List Group} (hg : groupOK false G = true) (hR : AllRootsOK G survO) (hP : PairCov) :
    NN129 := by
  intro S l g t _ nc two p hp q hq ⟨thp, xA, hxA, cxA, _, qA, hqA, hqAp, cqA⟩
    ⟨thq, xB, hxB, cxB, _, qB, hqB, hqBp, cqB⟩
  apply Classical.byContradiction
  intro hne
  obtain ⟨a, i, j, k, pA, rA, y, UA, hpA, hrA, eA, heA, RA⟩ := thinSR hg hR t two nc thp hxA cxA hqA hqAp cqA hp
  obtain ⟨a', i', j', k', pB, rB, y', UB, hpB, hrB, eB, heB, RB⟩ :=
    thinSR hg hR t two nc thq hxB cxB hqB hqBp cqB hq
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem heA
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem heB
  rcases Nat.le_total n b with h | h
  · exact nnCore hP t nc cxA.1 cxB.1 hne UA hpA hn RA UB hpB hb RB h
      (central t nc cxA.1 cxB.1 hne hqA cqA.1 hqAp hqB cqB.1 hqBp UA hpA hrA UB hpB hrB)
  · exact nnCore hP t nc cxB.1 cxA.1 (Ne.symm hne) UB hpB hb RB UA hpA hn RA h
      (central t nc cxB.1 cxA.1 (Ne.symm hne) hqB cqB.1 hqBp hqA cqA.1 hqAp UB hpB hrB UA hpA hrA)

end P20.E138
