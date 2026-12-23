module

public import P20.LastCases.Pair138

@[expose] public section

/-!
# E138N PairReal138: two realized single-colour families in one frame give a `PairRealized`
-/
namespace P20.E138
open P20 P20.NS P20.Chk202 P20.Builder202

variable {S : NS}

theorem beta_eq {a x i j k a' x' i' j' k' : Int} (fr : S.Frame a x i j k) (fr' : S.Frame a' x' i' j' k')
    {z z' : Nat} (hz : z < 5) (hz' : z' < 5) (he : atomOf a x i j k z = atomOf a' x' i' j' k' z') :
    betaOf fr z = betaOf fr' z' := by
  have c1 := betaOf_crit fr z hz
  have c2 := betaOf_crit fr' z' hz'
  rw [he] at c1
  have := S.criticalUnique c1 c2
  omega

/-- the critical multiple of an active letter of a realized table has three letters -/
theorem _root_.P20.NS.SingleRealized.crit {a x i j k p q r s : Int} {tab : List Nat} {sp : Nat}
    {ws : List (List Nat)} {st : Nat} {mid : Bool}
    (R : SingleRealized S a x i j k p q r s tab sp ws st mid) {c z : Nat} (hc : c < 10)
    (hsg : maskSingle (getAtD tab c 0) = some z) (u v : Int) :
    ∃ t, S.Atom t ∧ S.Uses (((betaOf R.fr z : Int) + 1) * atomOf a x i j k z) t ∧ t ≠ u ∧ t ≠ v := by
  obtain ⟨y, hy, hyNe1, hstOnly, hstOwn⟩ := R.hstamp
  obtain ⟨hz, htz, hall⟩ := maskSingle_some hsg
  have hent : S.Entry (pfOf4 p q r s (c / 5)) (atomOf a x i j k (c % 5)) (atomOf a x i j k z) := by
    refine ⟨R.pfP (c / 5), atomOf_atom R.fr (c % 5) (by omega), ?_⟩
    intro t ht hut
    obtain ⟨w, hw, rfl⟩ := atomOf_surj R.fr ht
    have hb := (R.htabExact c hc w hw).mpr hut
    have := (hall w hw).mp hb; subst this; rfl
  rcases hstOnly c hc z hsg with hz1 | hzy
  · subst hz1
    exact crit_not_subset_two_edge202 R.fr (by omega) R.hpa R.hri
      (fun e => by have := atomOf_inj R.fr (by omega : 0 < 5) (by omega : 2 < 5) e; omega) u v
  · subst z
    have honly : ∀ b, S.Atom b → S.Entry (pfOf4 p q r s (c / 5)) (atomOf a x i j k y) b →
        b = atomOf a x i j k 1 := by
      intro b hb hentB
      obtain ⟨w, hw, rfl⟩ := atomOf_surj R.fr hb
      have hcY : (c / 5) * 5 + y < 10 := by omega
      have hd : ((c / 5) * 5 + y) / 5 = c / 5 := by omega
      have hm : ((c / 5) * 5 + y) % 5 = y := by omega
      have htabY : getAtD tab ((c / 5) * 5 + y) 0 = bitOf w := by
        apply mask_lt32_ext (R.htabLt _ hcY)
          (by rcases hasBit_lt5_cases hw with rfl | rfl | rfl | rfl | rfl <;> decide)
        intro t ht
        cases hb' : hasBit (bitOf w) t
        · cases ha' : hasBit (getAtD tab ((c / 5) * 5 + y) 0) t
          · rfl
          · exfalso
            have hut := (R.htabExact _ hcY t ht).mp ha'
            rw [hd, hm] at hut
            have heq := hentB.2.2 (atomOf a x i j k t) (atomOf_atom R.fr t ht) hut
            have := atomOf_inj R.fr ht hw heq; subst this
            rw [(P20.NS.hasBit_bitOf hw hw).mpr rfl] at hb'; simp at hb'
        · have htw := (P20.NS.hasBit_bitOf hw ht).mp hb'; subst htw
          apply (R.htabExact _ hcY w hw).mpr
          rw [hd, hm]
          exact S.atSingle hentB.1.1 hentB.2.1 hentB.2.2
      have hsgW : maskSingle (getAtD tab ((c / 5) * 5 + y) 0) = some w := by
        rw [htabY]; rcases hasBit_lt5_cases hw with rfl | rfl | rfl | rfl | rfl <;> rfl
      rcases hstOnly _ hcY w hsgW with rfl | rfl
      · rfl
      · exfalso; exact S.noLoop hentB.1.1 _ (S.atSingle hentB.1.1 hentB.2.1 hentB.2.2)
    exact crit_not_subset_two_stamp202 R.fr hy (by omega : 1 < 5) hent honly R.hpa R.hri
      (fun e => by have := atomOf_inj R.fr (by omega : 0 < 5) (by omega : 2 < 5) e; omega) u v

theorem perm_bit : ∀ pm ∈ perms120, ∀ u < 5, maskMapPerm pm (bitOf u) = bitOf (getAtD pm u 9) := by
  decide +kernel

theorem wordsUnion_lt : ∀ ws : List Nat, wordsUnion ws < 32
  | [] => by decide
  | _ :: _ => maskOr_lt32 _ _

theorem union_perm {pm : List Nat} (hpm : pm ∈ perms120) (ws : List Nat) :
    wordsUnion (ws.map (maskMapPerm pm)) = maskMapPerm pm (wordsUnion ws) := by
  apply mask_lt32_ext (wordsUnion_lt _) (perm_lt pm hpm _)
  intro z hz
  rw [union_map hpm hz, perm_map hpm _ hz]

theorem map_eq_bit {pm : List Nat} (hpm : pm ∈ perms120) {w0 z : Nat} (hlt : w0 < 32) (hz : z < 5)
    (hwz : maskMapPerm pm w0 = bitOf z) : w0 = bitOf (invPerm pm z) := by
  have inv := perm_inv pm hpm
  have hz' := (inv z hz).1
  apply mask_lt32_ext hlt (by rcases hasBit_lt5_cases hz' with h | h | h | h | h <;> rw [h] <;> decide)
  intro t ht
  have := congrArg (fun m => hasBit m (getAtD pm t 9)) hwz
  try simp only at this
  rw [perm_map hpm w0 (inv t ht).2.2.1, (inv t ht).2.2.2] at this
  rw [this, hasBit_bitOf z hz _ (inv t ht).2.2.1, hasBit_bitOf _ hz' t ht]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq]
  exact ⟨fun h => by rw [h]; exact (inv t ht).2.2.2, fun h => by rw [← h, (inv z hz).2.1]⟩

theorem single_bit {u : Nat} (hu : u < 5) : maskSingle (bitOf u) = some u := by
  rcases hasBit_lt5_cases hu with h | h | h | h | h <;> rw [h] <;> rfl

theorem pf6_lo (p q r s u v : Int) {c : Nat} (hc : c < 10) : pfOf6 p q r s u v (c / 5) = pfOf4 p q r s (c / 5) := by
  rcases (by omega : c / 5 = 0 ∨ c / 5 = 1) with h | h <;> rw [h] <;> rfl

theorem pf6_hi (p q r s u v : Int) {c : Nat} (hc : c < 20) (h10 : 10 ≤ c) :
    pfOf6 p q r s u v (c / 5) = pfOf4 r s r s ((c - 10) / 5) := by
  rcases (by omega : c / 5 = 2 ∧ (c - 10) / 5 = 0 ∨ c / 5 = 3 ∧ (c - 10) / 5 = 1) with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    rw [h, h'] <;> rfl

theorem pf4_lo (p q r s r' s' : Int) {c : Nat} (hc : c < 10) : pfOf4 p q r s (c / 5) = pfOf4 p q r' s' (c / 5) := by
  rcases (by omega : c / 5 = 0 ∨ c / 5 = 1) with h | h <;> rw [h] <;> rfl

section
variable {a x i j k p q r s a' x' i' j' k' p' q' r' s' : Int} {tabA tabB : List Nat} {spA spB : Nat}
  {wA wB : List (List Nat)} {pm : List Nat} {md : Bool}
  (RA : SingleRealized S a x i j k p q r s tabA spA wA 1 md)
  (RB : SingleRealized S a' x' i' j' k' p' q' r' s' tabB spB wB 1 false)
  (hpm : pm ∈ perms120)
  (hfr : ∀ z < 5, atomOf a' x' i' j' k' z = atomOf a x i j k (getAtD pm z 9))
  (hUA : ∀ c < 10, wordsUnion (getAtD wA c []) = getAtD tabA c 0)
  (hUB : ∀ c < 10, wordsUnion (getAtD wB c []) = getAtD tabB c 0)
  (hSA : ∀ c < 10, 2 ≤ (getAtD wA c []).length → maskPop (wordsUnion (getAtD wA c [])) = 2 →
    ∀ z < 5, hasBit (wordsUnion (getAtD wA c [])) z = true → bitOf z ∈ getAtD wA c [])
  (hSB : ∀ c < 10, 2 ≤ (getAtD wB c []).length → maskPop (wordsUnion (getAtD wB c [])) = 2 →
    ∀ z < 5, hasBit (wordsUnion (getAtD wB c [])) z = true → bitOf z ∈ getAtD wB c [])
include RA RB hpm hfr hUA hUB hSA hSB

/-- **two realized families in one frame** (`md`: the first one is the mid colour) -/
theorem pairReal (se : Bool) (hse : se = true → p + a = p' + i) {u v : Int} (hu : S.P u) (hv : S.P v)
    (huv : u + v = S.F) (ex : Option (Nat × Nat))
    (hex : ∀ cEx tEx, ex = some (cEx, tEx) → se = true ∧ cEx < 5 ∧ tEx < 5 ∧ cEx ≠ tEx ∧
      S.Entry u (atomOf a x i j k tEx) (atomOf a x i j k cEx)) :
    PairRealized S a x i j k p q p' q' u v wA wB pm md se ex := by
  have inv := perm_inv pm hpm
  have hB : ∀ h < 5, atomOf a' x' i' j' k' (invPerm pm h) = atomOf a x i j k h := by
    intro h hh; rw [hfr _ (inv h hh).1, (inv h hh).2.1]
  have lenA := RA.hwordsLen
  -- cell decomposition
  have cellA : ∀ c < 10, getAtD (wA ++ translateWords10 wB pm) c [] = getAtD wA c [] := by
    intro c hc; exact getAtD_append_left _ _ _ _ (by omega)
  have cellB : ∀ c < 20, 10 ≤ c → getAtD (wA ++ translateWords10 wB pm) c [] =
      (getAtD wB (5 * ((c - 10) / 5) + invPerm pm ((c - 10) % 5)) []).map (maskMapPerm pm) := by
    intro c hc h10
    rw [getAtD_append_right _ _ _ _ (by omega), lenA, translate_cell _ _ (by omega)]
  have idxB : ∀ c < 20, 10 ≤ c → 5 * ((c - 10) / 5) + invPerm pm ((c - 10) % 5) < 10 ∧
      (5 * ((c - 10) / 5) + invPerm pm ((c - 10) % 5)) / 5 = (c - 10) / 5 ∧
      (5 * ((c - 10) / 5) + invPerm pm ((c - 10) % 5)) % 5 = invPerm pm (c % 5) := by
    intro c hc h10
    have e : (c - 10) % 5 = c % 5 := by omega
    rw [e]
    have := (inv (c % 5) (by omega)).1
    refine ⟨by omega, by omega, by omega⟩
  have cvB : ∀ c < 20, 10 ≤ c → pfOf6 p q p' q' u v (c / 5) + atomOf a x i j k (c % 5) =
      pfOf4 p' q' r' s' ((5 * ((c - 10) / 5) + invPerm pm ((c - 10) % 5)) / 5) +
        atomOf a' x' i' j' k' ((5 * ((c - 10) / 5) + invPerm pm ((c - 10) % 5)) % 5) := by
    intro c hc h10
    obtain ⟨_, h1, h2⟩ := idxB c hc h10
    rw [h1, h2, hB _ (by omega), pf6_hi _ _ _ _ _ _ hc h10, pf4_lo p' q' p' q' r' s' (by omega : (c - 10) < 10)]
  have cvA : ∀ c < 10, pfOf6 p q p' q' u v (c / 5) + atomOf a x i j k (c % 5) =
      pfOf4 p q r s (c / 5) + atomOf a x i j k (c % 5) := by
    intro c hc; rw [pf6_lo _ _ _ _ _ _ hc, pf4_lo p q p' q' r s hc]
  refine ⟨RA.fr, RA.hp, RA.hq, RA.hpq, RA.hmid, RB.hp, RB.hq, RB.hpq, hu, hv,
    huv, hse, RA.hno, lenA, RB.hwordsLen, ?_, ?_, ?_, ?_, ?_, hex⟩
  · -- exact supports
    intro c hc z hz
    by_cases h10 : c < 10
    · rw [cellA c h10, hUA c h10, cvA c h10]; exact RA.htabExact c h10 z hz
    · obtain ⟨hcB, _, _⟩ := idxB c hc (by omega)
      rw [cellB c hc (by omega), union_map hpm hz, hUB _ hcB, cvB c hc (by omega), ← hB z hz]
      exact RB.htabExact _ hcB _ (inv z hz).1
  · -- real words
    intro c hc w hw
    by_cases h10 : c < 10
    · rw [cellA c h10] at hw; rw [cvA c h10]; exact RA.hwordsReal c h10 w hw
    · obtain ⟨hcB, _, _⟩ := idxB c hc (by omega)
      rw [cellB c hc (by omega)] at hw
      obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
      obtain ⟨_, lst, hZ, hbits⟩ := RB.hwordsReal _ hcB w0 hw0
      refine ⟨perm_lt pm hpm w0, lst, by rw [cvB c hc (by omega)]; exact hZ, fun z hz => ?_⟩
      rw [perm_map hpm w0 hz, hbits _ (inv z hz).1, hB z hz]
  · -- pure words
    intro c hc w hw hpop z hz hwz lst hZ hm
    by_cases h10 : c < 10
    · rw [cellA c h10] at hw; rw [cvA c h10] at hZ
      exact RA.hpureNoMix c h10 w hw hpop (by omega) z hz hwz lst hZ hm
    · obtain ⟨hcB, _, _⟩ := idxB c hc (by omega)
      rw [cellB c hc (by omega)] at hw
      obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
      have hlt := (RB.hwordsReal _ hcB w0 hw0).1
      have hz' := (inv z hz).1
      have hw0z : w0 = bitOf (invPerm pm z) := map_eq_bit hpm hlt hz hwz
      rw [cvB c hc (by omega)] at hZ
      rw [← hB z hz] at hm ⊢
      exact RB.hpureNoMix _ hcB w0 hw0 (by rw [perm_pop pm hpm w0 hlt] at hpop; exact hpop) (by omega)
        _ hz' hw0z lst hZ hm
  · -- splits
    intro c hc
    dsimp only
    intro hlen hpop z hz hbit
    by_cases h10 : c < 10
    · rw [cellA c h10] at hlen hpop hbit ⊢; exact hSA c h10 hlen hpop z hz hbit
    · obtain ⟨hcB, _, _⟩ := idxB c hc (by omega)
      rw [cellB c hc (by omega)] at hlen hpop hbit ⊢
      simp only [List.length_map] at hlen
      have hz' := (inv z hz).1
      rw [union_map hpm hz] at hbit
      have hpop' : maskPop (wordsUnion (getAtD wB (5 * ((c - 10) / 5) + invPerm pm ((c - 10) % 5)) [])) = 2 := by
        rw [← hpop, union_perm hpm, perm_pop pm hpm _ (wordsUnion_lt _)]
      have := hSB _ hcB hlen hpop' _ hz' hbit
      refine List.mem_map.mpr ⟨_, this, ?_⟩
      rw [perm_bit pm hpm _ hz', (inv z hz).2.1]
  · -- active letters
    intro z hz ⟨c, hc, hsg⟩ t1 t2
    by_cases h10 : c < 10
    · rw [cellA c h10, hUA c h10] at hsg
      exact RA.crit h10 hsg t1 t2
    · obtain ⟨hcB, _, _⟩ := idxB c hc (by omega)
      rw [cellB c hc (by omega), union_perm hpm, hUB _ hcB] at hsg
      have hz' := (inv z hz).1
      have hb := map_eq_bit hpm (RB.htabLt _ hcB) hz (maskSingle_some hsg).2.1
      have hsg' := single_bit hz'; rw [← hb] at hsg'
      obtain ⟨t, ht, hu, h1, h2⟩ := RB.crit hcB hsg' t1 t2
      refine ⟨t, ht, ?_, h1, h2⟩
      rw [beta_eq RA.fr RB.fr hz hz' (hB z hz).symm, ← hB z hz]
      exact hu

end
end P20.E138
