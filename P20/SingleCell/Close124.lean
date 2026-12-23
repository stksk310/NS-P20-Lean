module

public import P20.SingleCell.Ext124

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable {S : NS}

/-!
# E124P Close124: Elimination of paired cells (E88 paired_close + E120-P)

Given `P : S.Paired124 l g p q x a b c d k` (and `noXInWd124` / `noXInWc124`),
derives `False`.
-/

/-- Forbidden configuration (2) of E88 `paired_close` §2:
    `U(p+x) = {c,d}`, `U(q+a) = {c,x}`, `p+x = βc*c + Q*d` (`Q ≥ 1`),
    `¬(U(C_c) ⊆ {c,x})`, and `¬Uses (p+b) d` yield a contradiction. -/
private theorem forbid2_124 {l g : List Int} {p q x a b c d Q : Int} {k βc : Nat}
    (P : S.Paired124 l g p q x a b c d k)
    (cc : S.Critical c (βc + 1))
    (hQ : 1 ≤ Q)
    (hpx : p + x = (βc : Int) * c + Q * d)
    (uqaC : S.Uses (q + a) c) (uqaX : S.Uses (q + a) x)
    (uqaOnly : ∀ z, S.Atom z → S.Uses (q + a) z → z = c ∨ z = x)
    (hCcNotCX : ¬ ∀ y, S.Atom y → S.Uses (mult c (βc + 1)) y → y = c ∨ y = x)
    (npbD : ¬ S.Uses (p + b) d) : False := by
  have ⟨hx, ha, hb, hc, hd⟩ := (⟨P.fr.ha, P.fr.hx, P.fr.hi, P.fr.hj, P.fr.hk⟩ :
    S.Atom x ∧ S.Atom a ∧ S.Atom b ∧ S.Atom c ∧ S.Atom d)
  have ⟨⟨xa, xb, xc, xd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cne⟩ := P.neAtoms
  have ⟨uxa, uxb⟩ := P.critXUsesAB
  obtain ⟨u, v, hu0, hv0, hqaW⟩ :=
    rowWordAny (S := S) (P.hq.1.2 a ha.1 ha.2.1) (fun z hz uz => (uqaOnly z hz uz).symm)
  -- u ≥ 1 and v ≥ 1 by noPureWithX124
  have npure := S.noPureWithX124 hx ha hb hc (Ne.symm xa) (Ne.symm xb) ab (Ne.symm xc)
    P.critX cc uxa uxb (fun z hz uz => (uqaOnly z hz uz).symm) uqaX uqaC
  have hu1 : 1 ≤ u := by
    by_cases h0 : u = 0
    · exfalso; rw [h0, Int.zero_mul, Int.zero_add] at hqaW; exact npure.2 v hqaW hv0
    · omega
  have hv1 : 1 ≤ v := by
    by_cases h0 : v = 0
    · exfalso; rw [h0, Int.zero_mul, Int.add_zero] at hqaW; exact npure.1 u hqaW hu0
    · omega
  -- v ≤ βc (else U(C_c) ⊆ U(q+a) = {c, x})
  have hvLe : v ≤ (βc : Int) := by
    by_cases hge : ((βc + 1 : Nat) : Int) ≤ v
    · exfalso
      apply hCcNotCX
      intro y hy uy
      exact uqaOnly y hy (S.critSubUses124 hc hge (S.scaleMem hx.1 hu0) (by omega) uy)
    · omega
  -- u < k (else a = b + (u - k)*x + v*c contradicts atomicity of a)
  have huLt : u < (k : Int) := by
    by_cases hge : (k : Int) ≤ u
    · exfalso
      have hB := P.hB
      rw [multValue x k] at hB
      have haEq : a = b + ((u - (k : Int)) * x + v * c) := by
        rw [Int.sub_mul]; omega
      have hpos : 0 < (u - (k : Int)) * x + v * c := by
        have h1 : 0 ≤ (u - (k : Int)) * x := Int.mul_nonneg (by omega) (by have := hx.2.1; omega)
        have h2 : 0 < v * c := by
          have := Int.mul_le_mul_of_nonneg_right hv1 (by have := hc.2.1; omega : (0 : Int) ≤ c)
          simp at this; have := hc.2.1; omega
        omega
      exact S.atomNoSum124 ha hb.1
        (S.add (S.scaleMem hx.1 (by omega)) (S.scaleMem hc.1 hv0)) hb.2.1 hpos haEq
    · omega
  -- Now p + b = (k - u - 1)*x + a + (βc - v)*c + Q*d uses d!
  have hpbEq : p + b = Q * d + (((k : Int) - u - 1) * x + a + ((βc : Int) - v) * c) := by
    have hA := P.hA; have hB := P.hB
    rw [multValue x k] at hA hB
    rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.one_mul]
    omega
  have upd : S.Uses (p + b) d :=
    S.usesOfScale124 hd hQ
      (S.add (S.add (S.scaleMem hx.1 (by omega)) ha.1) (S.scaleMem hc.1 (by omega))) hpbEq
  exact npbD upd

/-- Helper for `paired_close` §§3–4: if `U(p+x) = {c, d}` and `¬(U(C_c) ⊆ {c, d})` and
    `¬(U(C_d) ⊆ {c, d})`, then any word `p+x = P0*c + Q*d` has `1 ≤ P0 < α_c` and `1 ≤ Q < α_d`. -/
private theorem pxStrictCD124 {l g : List Int} {p q x a b c d : Int} {k βc βd : Nat}
    (P : S.Paired124 l g p q x a b c d k)
    (cc : S.Critical c (βc + 1)) (cd : S.Critical d (βd + 1))
    (upxC : S.Uses (p + x) c) (upxD : S.Uses (p + x) d)
    (upxOnly : ∀ z, S.Atom z → S.Uses (p + x) z → z = c ∨ z = d)
    (hCdNotCD : ¬ ∀ y, S.Atom y → S.Uses (mult d (βd + 1)) y → y = d ∨ y = c) :
    ∃ P0 Q : Int, 1 ≤ P0 ∧ P0 ≤ (βc : Int) ∧ 1 ≤ Q ∧ Q ≤ (βd : Int) ∧
      p + x = P0 * c + Q * d := by
  have ⟨hx, ha, hb, hc, hd⟩ := (⟨P.fr.ha, P.fr.hx, P.fr.hi, P.fr.hj, P.fr.hk⟩ :
    S.Atom x ∧ S.Atom a ∧ S.Atom b ∧ S.Atom c ∧ S.Atom d)
  have ⟨_, _, _, cne⟩ := P.neAtoms
  have hCcNotCD : ¬ ∀ y, S.Atom y → S.Uses (mult c (βc + 1)) y → y = c ∨ y = d := by
    intro onlyC
    have eq := S.critTwo124 hc hd cne cc cd onlyC
    exact hCdNotCD (fun y hy uy => (onlyC y hy (eq ▸ uy)).symm)
  obtain ⟨P0, Q, hP0, hQ0, hpx⟩ := rowWordAny (S := S) (P.hp.1.2 x hx.1 hx.2.1) upxOnly
  have hP0le : P0 ≤ (βc : Int) := by
    by_cases hge : ((βc + 1 : Nat) : Int) ≤ P0
    · exfalso
      exact hCcNotCD (fun y hy uy =>
        upxOnly y hy (S.critSubUses124 hc hge (S.scaleMem hd.1 hQ0) hpx uy))
    · omega
  have hQle : Q ≤ (βd : Int) := by
    by_cases hge : ((βd + 1 : Nat) : Int) ≤ Q
    · exfalso
      exact hCdNotCD (fun y hy uy =>
        (upxOnly y hy (S.critSubUses124 hd hge (S.scaleMem hc.1 hP0) (by omega) uy)).symm)
    · omega
  have hP0pos : 1 ≤ P0 := by
    by_cases h0 : P0 = 0
    · exfalso
      rw [h0, Int.zero_mul, Int.zero_add] at hpx
      have ge := S.critGeOfUses124 hd hc cne cd hQ0 (hpx ▸ upxC)
      omega
    · omega
  have hQpos : 1 ≤ Q := by
    by_cases h0 : Q = 0
    · exfalso
      rw [h0, Int.zero_mul, Int.add_zero] at hpx
      have ge := S.critGeOfUses124 hc hd (Ne.symm cne) cc hP0 (hpx ▸ upxD)
      omega
    · omega
  exact ⟨P0, Q, hP0pos, hP0le, hQpos, hQle, hpx⟩

/-- **E88 `paired_close` §3**: case `¬Uses (q+c) b` (under `¬Uses (p+c) a` and config (1)). -/
private theorem caseNoB124 {l g : List Int} {p q x a b c d : Int} {k : Nat}
    (P : S.Paired124 l g p q x a b c d k)
    (nwcX : ¬ S.Uses (Paired124.W x k a b c) x)
    (nwdX : ¬ S.Uses (Paired124.W x k a b d) x)
    (npcA : ¬ S.Uses (p + c) a) (nqcB : ¬ S.Uses (q + c) b)
    (updA : S.Uses (p + d) a) (uqdB : S.Uses (q + d) b)
    (npbD : ¬ S.Uses (p + b) d) (nqaD : ¬ S.Uses (q + a) d)
    (nwdC : ¬ S.Uses (Paired124.W x k a b d) c) : False := by
  have ⟨hx, ha, hb, hc, hd⟩ := (⟨P.fr.ha, P.fr.hx, P.fr.hi, P.fr.hj, P.fr.hk⟩ :
    S.Atom x ∧ S.Atom a ∧ S.Atom b ∧ S.Atom c ∧ S.Atom d)
  have ⟨⟨xa, xb, xc, xd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cne⟩ := P.neAtoms
  have ⟨mx, ma, mb, mc, md⟩ := P.memG
  have ⟨epc, eqc, _⟩ := P.wRel c
  have ⟨epd, eqd, _⟩ := P.wRel d
  have ⟨wmc, wpc, nuc⟩ := P.wProps hc (Ne.symm xc) (Ne.symm ac) (Ne.symm bc)
  have ⟨wmd, wpd, nud⟩ := P.wProps hd (Ne.symm xd) (Ne.symm ad) (Ne.symm bd)
  have ⟨uxa, uxb⟩ := P.critXUsesAB
  -- W_c has support {d}, so W_c = D_d and C_d = c + W_d
  have nwcA : ¬ S.Uses (Paired124.W x k a b c) a := fun u =>
    npcA (by unfold Uses at u ⊢; exact S.via (S.add hb.1 u) (by omega))
  have nwcB : ¬ S.Uses (Paired124.W x k a b c) b := fun u =>
    nqcB (by unfold Uses at u ⊢; exact S.via (S.add ha.1 u) (by omega))
  have sglWc : S.Single (Paired124.W x k a b c) d := by
    intro z hz uz
    rcases P.fr.gen z hz with rfl | rfl | rfl | rfl | rfl
    · exact absurd uz nwcB
    · exact absurd uz nwcX
    · exact absurd uz nwcA
    · exact absurd uz nuc
    · rfl
  obtain ⟨βd, hWcEq⟩ := S.onlyMult wmc sglWc
  have hβd1 : 1 ≤ βd := by
    cases βd with
    | zero => rw [zeroMult] at hWcEq; omega
    | succ _ => omega
  obtain ⟨αd, cd0⟩ := S.criticalExists hd hc cne
  have hCdEq : mult d (βd + 1) = c + Paired124.W x k a b d := by
    rw [nextMult, ← hWcEq]; unfold Paired124.W; omega
  have hαdLe : αd ≤ βd + 1 := by
    have uc : S.Uses (mult d (βd + 1)) c := S.usesOfAdd124 wmd (by omega)
    have := S.critGeOfUses124 hd hc cne cd0 (by omega : (0 : Int) ≤ ((βd + 1 : Nat) : Int))
      (by rwa [← multValue d (βd + 1)])
    omega
  have hαdGe : βd + 1 ≤ αd := by
    by_cases hlt : αd ≤ βd
    · exfalso
      obtain ⟨y, hy, yne, uy⟩ := S.critUsesOther124 hd cd0
      have uyW : S.Uses (Paired124.W x k a b c) y := by
        rw [hWcEq]; unfold Uses at uy ⊢; exact S.via (S.add uy (S.diffMult hd.1 hlt)) (by omega)
      exact yne (sglWc y hy uyW)
    · omega
  have cd : S.Critical d (βd + 1) := (show αd = βd + 1 by omega) ▸ cd0
  -- C_d = c + W_d uses a or b (since W_d > 0 and U(W_d) ⊆ {a, b}), so ¬(U(C_d) ⊆ {c, d})
  have hCdNotCD : ¬ ∀ y, S.Atom y → S.Uses (mult d (βd + 1)) y → y = d ∨ y = c := by
    intro onlyD
    obtain ⟨y, hy, uy⟩ := S.anyUse wmd wpd
    have uyCd : S.Uses (mult d (βd + 1)) y := by
      rw [hCdEq]; unfold Uses at uy ⊢; exact S.via (S.add hc.1 uy) (by omega)
    rcases onlyD y hy uyCd with rfl | rfl
    · exact nud uy
    · exact nwdC uy
  -- Both p+c and q+c use d; both p+d and q+d use a, b
  have upcB : S.Uses (p + c) b := S.usesOfAdd124 wmc (by omega)
  have uqcA : S.Uses (q + c) a := S.usesOfAdd124 wmc (by omega)
  have uWcD : S.Uses (Paired124.W x k a b c) d :=
    S.usesOfScale124 hd (c := (βd : Int)) (by omega) S.zero (by rw [hWcEq, multValue d βd]; omega)
  have upcD : S.Uses (p + c) d := by
    unfold Uses at uWcD ⊢; exact S.via (S.add hb.1 uWcD) (by omega)
  have uqcD : S.Uses (q + c) d := by
    unfold Uses at uWcD ⊢; exact S.via (S.add ha.1 uWcD) (by omega)
  have updB : S.Uses (p + d) b := S.usesOfAdd124 wmd (by omega)
  have uqdA : S.Uses (q + d) a := S.usesOfAdd124 wmd (by omega)
  -- At least one of p+x, q+x has U = {c, d}!
  -- Prove a symmetric continuation once oriented so U(p+x) = {c, d}.
  suffices hOriented : ∀ {p0 q0 a0 b0 : Int} (P0 : S.Paired124 l g p0 q0 x a0 b0 c d k),
      Paired124.W x k a0 b0 c = mult d βd →
      ¬ S.Uses (p0 + b0) d → ¬ S.Uses (q0 + a0) d →
      S.Uses (p0 + x) c → S.Uses (p0 + x) d →
      (∀ z, S.Atom z → S.Uses (p0 + x) z → z = c ∨ z = d) → False by
    -- Helper: if ¬Uses (p+x) i (i ∈ {c,d}), then either occ(q+i) ≥ 3 or P(p+x-i)
    have failP (i : Int) (hi : i = c ∨ i = d) (nu : ¬ S.Uses (p + x) i) :
        3 ≤ S.occ g (q + i) ∨ S.P (p + x - i) := by
      by_cases uq : S.Uses (q + i) x
      · left
        rcases hi with rfl | rfl
        · exact S.occGeThree124 P.t.nd mx ma md xa xd ad uq uqcA uqcD
        · exact S.occGeThree124 P.t.nd mx ma mb xa xb ab uq uqdA uqdB
      · right
        rcases hi with rfl | rfl
        · exact P.missingPF (Ne.symm xc) nu uq
        · exact P.missingPF (Ne.symm xd) nu uq
    have failQ (i : Int) (hi : i = c ∨ i = d) (nu : ¬ S.Uses (q + x) i) :
        3 ≤ S.occ g (p + i) ∨ S.P (p + i - x) := by
      by_cases up : S.Uses (p + i) x
      · left
        rcases hi with rfl | rfl
        · exact S.occGeThree124 P.t.nd mx mb md xb xd bd up upcB upcD
        · exact S.occGeThree124 P.t.nd mx ma mb xa xb ab up updA updB
      · right
        rcases hi with rfl | rfl
        · exact P.missingPF xc up nu
        · exact P.missingPF xd up nu
    -- Show either (Uses (p+x) c ∧ Uses (p+x) d ∧ occ(p+x) ≤ 2) or same for q+x
    have hUseTwo (r : Int) (hr : r = p ∨ r = q) (uC : S.Uses (r + x) c) (uD : S.Uses (r + x) d)
        (hle : S.occ g (r + x) ≤ 2) :
        ∀ z, S.Atom z → S.Uses (r + x) z → z = c ∨ z = d := by
      intro z hz uz
      by_cases hcd : z = c ∨ z = d; exact hcd
      exfalso
      have hne1 : z ≠ c := fun h => hcd (.inl h)
      have hne2 : z ≠ d := fun h => hcd (.inr h)
      have h3 := S.occGeThree124 P.t.nd ((P.t.atoms z).mpr hz) mc md hne1 hne2 cne uz uC uD
      omega
    have npxCD : ¬ (S.Uses (p + x) c ∧ S.Uses (p + x) d ∧ S.occ g (p + x) ≤ 2) →
        S.Uses (q + x) c ∧ S.Uses (q + x) d ∧ S.occ g (q + x) ≤ 2 := by
      intro hno
      -- Either p+x fails to use c, or fails to use d, or occ(p+x) ≥ 3
      by_cases uC : S.Uses (p + x) c
      · by_cases uD : S.Uses (p + x) d
        · have h3 : 3 ≤ S.occ g (p + x) := by
            by_cases hle : S.occ g (p + x) ≤ 2
            · exact absurd ⟨uC, uD, hle⟩ hno
            · omega
          have hqLe : S.occ g (q + x) ≤ 2 := by
            by_cases hq3 : 3 ≤ S.occ g (q + x)
            · exact absurd hq3 (P.noTwoThreeRows.1 x mx h3)
            · omega
          have uqC : S.Uses (q + x) c := by
            by_cases h : S.Uses (q + x) c; exact h
            exfalso
            rcases failQ c (.inl rfl) h with h3' | hP
            · exact P.noTwoThreeRows.2.1 x c mx mc xc h3 h3'
            · exact P.noOtherMissingOfExcess ⟨x, mx, .inl h3⟩ mc mx xc (by omega) hP
          have uqD : S.Uses (q + x) d := by
            by_cases h : S.Uses (q + x) d; exact h
            exfalso
            rcases failQ d (.inr rfl) h with h3' | hP
            · exact P.noTwoThreeRows.2.1 x d mx md xd h3 h3'
            · exact P.noOtherMissingOfExcess ⟨x, mx, .inl h3⟩ md mx xd (by omega) hP
          exact ⟨uqC, uqD, hqLe⟩
        · -- ¬Uses (p+x) d consumes the 1 budget unit
          rcases failP d (.inr rfl) uD with h3 | hP
          · have hqLe : S.occ g (q + x) ≤ 2 := by
              by_cases hq3 : 3 ≤ S.occ g (q + x)
              · exact absurd hq3 (P.noTwoThreeRows.2.2.1 d x md mx (Ne.symm xd) h3)
              · omega
            have uqC : S.Uses (q + x) c := by
              by_cases h : S.Uses (q + x) c; exact h
              exfalso
              rcases failQ c (.inl rfl) h with h3' | hP'
              · exact P.noTwoThreeRows.2.2.2 c d mc md cne h3' h3
              · exact P.noOtherMissingOfExcess ⟨d, md, .inr h3⟩ mc mx xc (by omega) hP'
            have uqD : S.Uses (q + x) d := by
              by_cases h : S.Uses (q + x) d; exact h
              exfalso
              rcases failQ d (.inr rfl) h with h3' | hP'
              · exact P.noTwoThreeRows.1 d md h3' h3
              · exact P.noOtherMissingOfExcess ⟨d, md, .inr h3⟩ md mx xd (by omega) hP'
            exact ⟨uqC, uqD, hqLe⟩
          · have hqLe : S.occ g (q + x) ≤ 2 := by
              by_cases hq3 : 3 ≤ S.occ g (q + x)
              · exact absurd hP (P.noOtherMissingOfExcess ⟨x, mx, .inr hq3⟩ mx md (Ne.symm xd) (by omega))
              · omega
            have uqC : S.Uses (q + x) c := by
              by_cases h : S.Uses (q + x) c; exact h
              exfalso
              rcases failQ c (.inl rfl) h with h3' | hP'
              · exact P.noOtherMissingOfExcess ⟨c, mc, .inl h3'⟩ mx md (Ne.symm xd) (by omega) hP
              · exact P.noTwoOtherMissing mx md mc mx (Ne.symm xd) xc (by omega) (by omega) (by omega) hP hP'
            have uqD : S.Uses (q + x) d := by
              by_cases h : S.Uses (q + x) d; exact h
              exfalso
              rcases failQ d (.inr rfl) h with h3' | hP'
              · exact P.noOtherMissingOfExcess ⟨d, md, .inl h3'⟩ mx md (Ne.symm xd) (by omega) hP
              · exact P.noTwoOtherMissing mx md md mx (Ne.symm xd) xd (by omega) (by omega) (by omega) hP hP'
            exact ⟨uqC, uqD, hqLe⟩
      · -- ¬Uses (p+x) c consumes the 1 budget unit
        rcases failP c (.inl rfl) uC with h3 | hP
        · have hqLe : S.occ g (q + x) ≤ 2 := by
            by_cases hq3 : 3 ≤ S.occ g (q + x)
            · exact absurd hq3 (P.noTwoThreeRows.2.2.1 c x mc mx (Ne.symm xc) h3)
            · omega
          have uqC : S.Uses (q + x) c := by
            by_cases h : S.Uses (q + x) c; exact h
            exfalso
            rcases failQ c (.inl rfl) h with h3' | hP'
            · exact P.noTwoThreeRows.1 c mc h3' h3
            · exact P.noOtherMissingOfExcess ⟨c, mc, .inr h3⟩ mc mx xc (by omega) hP'
          have uqD : S.Uses (q + x) d := by
            by_cases h : S.Uses (q + x) d; exact h
            exfalso
            rcases failQ d (.inr rfl) h with h3' | hP'
            · exact P.noTwoThreeRows.2.2.2 d c md mc (Ne.symm cne) h3' h3
            · exact P.noOtherMissingOfExcess ⟨c, mc, .inr h3⟩ md mx xd (by omega) hP'
          exact ⟨uqC, uqD, hqLe⟩
        · have hqLe : S.occ g (q + x) ≤ 2 := by
            by_cases hq3 : 3 ≤ S.occ g (q + x)
            · exact absurd hP (P.noOtherMissingOfExcess ⟨x, mx, .inr hq3⟩ mx mc (Ne.symm xc) (by omega))
            · omega
          have uqC : S.Uses (q + x) c := by
            by_cases h : S.Uses (q + x) c; exact h
            exfalso
            rcases failQ c (.inl rfl) h with h3' | hP'
            · exact P.noOtherMissingOfExcess ⟨c, mc, .inl h3'⟩ mx mc (Ne.symm xc) (by omega) hP
            · exact P.noTwoOtherMissing mx mc mc mx (Ne.symm xc) xc (by omega) (by omega) (by omega) hP hP'
          have uqD : S.Uses (q + x) d := by
            by_cases h : S.Uses (q + x) d; exact h
            exfalso
            rcases failQ d (.inr rfl) h with h3' | hP'
            · exact P.noOtherMissingOfExcess ⟨d, md, .inl h3'⟩ mx mc (Ne.symm xc) (by omega) hP
            · exact P.noTwoOtherMissing mx mc md mx (Ne.symm xc) xd (by omega) (by omega) (by omega) hP hP'
          exact ⟨uqC, uqD, hqLe⟩
    by_cases hp2 : S.Uses (p + x) c ∧ S.Uses (p + x) d ∧ S.occ g (p + x) ≤ 2
    · exact hOriented P hWcEq npbD nqaD hp2.1 hp2.2.1 (hUseTwo p (.inl rfl) hp2.1 hp2.2.1 hp2.2.2)
    · obtain ⟨uC, uD, hle⟩ := npxCD hp2
      have wce : Paired124.W x k b a c = mult d βd := by unfold Paired124.W at hWcEq ⊢; omega
      exact hOriented P.swapPQ wce nqaD npbD uC uD (hUseTwo q (.inr rfl) uC uD hle)
  -- Now oriented: U(p0 + x) = {c, d}
  intro p0 q0 a0 b0 P0 hWc0 npbD0 nqaD0 upxC0 upxD0 upxOnly0
  have ⟨hx0, ha0, hb0, hc0, hd0⟩ := (⟨P0.fr.ha, P0.fr.hx, P0.fr.hi, P0.fr.hj, P0.fr.hk⟩ :
    S.Atom x ∧ S.Atom a0 ∧ S.Atom b0 ∧ S.Atom c ∧ S.Atom d)
  have ⟨⟨xa0, xb0, xc0, xd0⟩, ⟨ab0, ac0, ad0⟩, ⟨bc0, bd0⟩, cne0⟩ := P0.neAtoms
  obtain ⟨βc, hβc1, cc⟩ := S.critExistsNat124 hc0 ha0 ac0
  obtain ⟨P0c, Q, hP0pos, hP0le, hQpos, hQle, hpxEq⟩ :=
    pxStrictCD124 P0 cc cd upxC0 upxD0 upxOnly0 hCdNotCD
  -- (P0c + 1)*c = x + b0 + (βd - Q)*d ⇒ P0c = βc and C_c uses b0
  have hCcEq : (P0c + 1) * c = x + b0 + ((βd : Int) - Q) * d := by
    have hA0 := P0.hA
    have hAc : mult x k + c = a0 + b0 + mult d βd := by
      rw [← hWc0]; unfold Paired124.W; omega
    rw [multValue d βd] at hAc
    rw [Int.add_mul, Int.sub_mul, Int.one_mul]
    omega
  have hP0ge : ((βc + 1 : Nat) : Int) ≤ P0c + 1 := by
    have ub : S.Uses ((P0c + 1) * c) b0 :=
      S.usesOfAdd124 (S.add hx0.1 (S.scaleMem hd0.1 (n := (βd : Int) - Q) (by omega))) (by omega)
    exact S.critGeOfUses124 hc0 hb0 bc0 cc (by omega) ub
  have hP0eq : P0c = (βc : Int) := by omega
  have hCcNotCX : ¬ ∀ y, S.Atom y → S.Uses (mult c (βc + 1)) y → y = c ∨ y = x := by
    intro onlyCX
    have ub : S.Uses (mult c (βc + 1)) b0 := by
      have mv : mult c (βc + 1) = (P0c + 1) * c := by
        rw [multValue c (βc + 1), Int.natCast_add, Int.natCast_one, ← hP0eq]
      rw [mv]
      exact S.usesOfAdd124 (S.add hx0.1 (S.scaleMem hd0.1 (n := (βd : Int) - Q) (by omega))) (by omega)
    rcases onlyCX b0 hb0 ub with h | h <;> omega
  -- q0 + x cannot also have U(q0 + x) = {c, d} (else a0 - b0 = (Q' - Q)*d)
  have uqxB0 : S.Uses (q0 + x) b0 := by
    by_cases h : S.Uses (q0 + x) b0; exact h
    exfalso
    have nqxX : ¬ S.Uses (q0 + x) x := S.noLoop P0.hq.1 x
    have nqxA : ¬ S.Uses (q0 + x) a0 :=
      fun u => P0.noBothUses xa0 (S.atSingle P0.hp.1 ha0 P0.ea.2.2) u
    obtain ⟨uqxC, uqxD, uqxOnly⟩ :=
      P0.twoSupportOfForbid P0.fr.nd (P0.covFrame (fun _ => Iff.rfl))
        (P0.occGeTwoQ hx0 xb0) nqxX nqxA h
    obtain ⟨P0', Q', hP0'pos, hP0'le, hQ'pos, hQ'le, hqxEq⟩ :=
      pxStrictCD124 P0.swapPQ cc cd uqxC uqxD uqxOnly hCdNotCD
    have hCcEq' : (P0' + 1) * c = x + a0 + ((βd : Int) - Q') * d := by
      have hB0 := P0.hB
      have hAc : mult x k + c = a0 + b0 + mult d βd := by
        rw [← hWc0]; unfold Paired124.W; omega
      rw [multValue d βd] at hAc
      rw [Int.add_mul, Int.sub_mul, Int.one_mul]
      omega
    have hP0'ge : ((βc + 1 : Nat) : Int) ≤ P0' + 1 := by
      have ua : S.Uses ((P0' + 1) * c) a0 :=
        S.usesOfAdd124 (S.add hx0.1 (S.scaleMem hd0.1 (n := (βd : Int) - Q') (by omega))) (by omega)
      exact S.critGeOfUses124 hc0 ha0 ac0 cc (by omega) ua
    have hP0'eq : P0' = (βc : Int) := by omega
    have diffEq : a0 - b0 = (Q' - Q) * d := by
      have hA0 := P0.hA; have hB0 := P0.hB
      rw [hP0eq] at hpxEq; rw [hP0'eq] at hqxEq
      rw [Int.sub_mul]; omega
    exact S.atomNoDiffMult124 ha0 hb0 hd0 ab0 diffEq
  -- From Uses (q0+x) b0 → ¬Uses (p0+b0) x → U(p0+b0) = {a0, c} → U(q0+a0) = {c, x} → forbid2_124!
  have npbX : ¬ S.Uses (p0 + b0) x := fun u => P0.noBothUses xb0 u uqxB0
  have npbB : ¬ S.Uses (p0 + b0) b0 := S.noLoop P0.hp.1 b0
  have ndPb : [x, b0, d, a0, c].Nodup := by
    simp [xa0, xb0, xc0, xd0, ab0, ac0, ad0, bc0, bd0, cne0, Ne.symm xa0, Ne.symm xb0,
      Ne.symm xc0, Ne.symm xd0, Ne.symm ab0, Ne.symm ac0, Ne.symm ad0, Ne.symm bc0, Ne.symm bd0,
      Ne.symm cne0]
  obtain ⟨upbA, _, _⟩ :=
    P0.twoSupportOfForbid ndPb (P0.covFrame (by intro z; simp; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp)))
      (P0.occGeTwoP hb0 (Ne.symm ab0)) npbX npbB npbD0
  have nqaB : ¬ S.Uses (q0 + a0) b0 := fun u => P0.noBothUses ab0 upbA u
  have nqaA : ¬ S.Uses (q0 + a0) a0 := S.noLoop P0.hq.1 a0
  have ndQa : [a0, b0, d, c, x].Nodup := by
    simp [xa0, xb0, xc0, xd0, ab0, ac0, ad0, bc0, bd0, cne0, Ne.symm xa0, Ne.symm xb0,
      Ne.symm xc0, Ne.symm xd0, Ne.symm ab0, Ne.symm ac0, Ne.symm ad0, Ne.symm bc0, Ne.symm bd0,
      Ne.symm cne0]
  obtain ⟨uqaC, uqaX, uqaOnly⟩ :=
    P0.twoSupportOfForbid ndQa (P0.covFrame (by intro z; simp; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp)))
      (P0.occGeTwoQ ha0 ab0) nqaA nqaB nqaD0
  exact forbid2_124 P0 cc hQpos (hP0eq ▸ hpxEq) uqaC uqaX uqaOnly hCcNotCX npbD0

private theorem caseHasBTail124 {l g : List Int} {p q x a b c d e I J : Int} {k βa βb : Nat}
    (P : S.Paired124 l g p q x a b c d k)
    (nwcX : ¬ S.Uses (Paired124.W x k a b c) x)
    (npcA : ¬ S.Uses (p + c) a) (npbD : ¬ S.Uses (p + b) d)
    (npcX : ¬ S.Uses (p + c) x) (npdX : ¬ S.Uses (p + d) x)
    (uqaC : S.Uses (q + a) c) (uqaX : S.Uses (q + a) x)
    (uqaOnly : ∀ z, S.Atom z → S.Uses (q + a) z → z = c ∨ z = x)
    (upxC : S.Uses (p + x) c) (upxD : S.Uses (p + x) d)
    (upxOnly : ∀ z, S.Atom z → S.Uses (p + x) z → z = c ∨ z = d)
    (upcD : S.Uses (p + c) d)
    (upcOnly : ∀ z, S.Atom z → S.Uses (p + c) z → z = b ∨ z = d)
    (ca : S.Critical a (βa + 1)) (cb : S.Critical b (βb + 1))
    (uCaX : S.Uses (mult a (βa + 1)) x)
    (he1 : 1 ≤ e) (hI0 : 0 ≤ I) (_hJ0 : 0 ≤ J)
    (hWdW : Paired124.W x k a b d = I * a + J * b)
    (hIlt : I + 1 ≤ (βa : Int))
    (hJ2Eq : (J + 2) * b = ((βa : Int) - I) * a + e * x + d)
    (hJ2ge : ((βb + 1 : Nat) : Int) ≤ J + 2)
    (hCbNotBD : ¬ ∀ y, S.Atom y → S.Uses (mult b (βb + 1)) y → y = b ∨ y = d) : False := by
  have ⟨hx, ha, hb, hc, hd⟩ := (⟨P.fr.ha, P.fr.hx, P.fr.hi, P.fr.hj, P.fr.hk⟩ :
    S.Atom x ∧ S.Atom a ∧ S.Atom b ∧ S.Atom c ∧ S.Atom d)
  have ⟨⟨xa, xb, xc, xd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cne⟩ := P.neAtoms
  have ⟨epc, eqc, _⟩ := P.wRel c
  have ⟨epd, eqd, _⟩ := P.wRel d
  have ⟨wmc, wpc, nuc⟩ := P.wProps hc (Ne.symm xc) (Ne.symm ac) (Ne.symm bc)
  -- W_c = L*b + M*d with L ≥ 0, M ≥ 1
  have nwcA : ¬ S.Uses (Paired124.W x k a b c) a := fun u =>
    npcA (by unfold Uses at u ⊢; exact S.via (S.add hb.1 u) (by omega))
  have onlyWc : ∀ z, S.Atom z → S.Uses (Paired124.W x k a b c) z → z = b ∨ z = d := by
    intro z hz uz
    rcases P.fr.gen z hz with rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact absurd uz nwcX
    · exact absurd uz nwcA
    · exact absurd uz nuc
    · exact .inr rfl
  obtain ⟨L, M, hL0, hM0, hWcW⟩ := rowWordAny (S := S) wmc onlyWc
  have hM1 : 1 ≤ M := by
    by_cases h0 : M = 0
    · exfalso
      rw [h0, Int.zero_mul, Int.add_zero] at hWcW
      have hpcB : p + c = (L + 1) * b := by rw [Int.add_mul, Int.one_mul]; omega
      have ge := S.critGeOfUses124 hb hd (Ne.symm bd) cb (by omega) (hpcB ▸ upcD)
      exact hCbNotBD (fun y hy uy =>
        upcOnly y hy (S.critSubUses124 hb ge S.zero (by omega) uy))
    · omega
  -- Hence q+c uses d → ¬Uses (p+d) c → U(p+d) = {a, b}
  have uqcD : S.Uses (q + c) d :=
    S.usesOfScale124 hd hM1 (S.add ha.1 (S.scaleMem hb.1 hL0)) (by omega)
  have npdC : ¬ S.Uses (p + d) c := fun u => P.noBothUses cne u uqcD
  have npdD : ¬ S.Uses (p + d) d := S.noLoop P.hp.1 d
  have ndPd : [x, c, d, a, b].Nodup := by
    simp [xa, xb, xc, xd, ab, ac, ad, bc, bd, cne, Ne.symm xa, Ne.symm xb, Ne.symm xc, Ne.symm xd,
      Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cne]
  obtain ⟨_, _, updOnly⟩ :=
    P.twoSupportOfForbid ndPd (P.covFrame (by intro z; simp; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp)))
      (P.occGeTwoP hd (Ne.symm ad)) npdX npdC npdD
  -- J + 2 = βb + 1 (else U(C_b) ⊆ {a, b} → C_b = C_a, contradicting uCaX)
  have hJ2eq : J + 2 = ((βb + 1 : Nat) : Int) := by
    by_cases hgt : ((βb + 1 : Nat) : Int) ≤ J + 1
    · exfalso
      have hpdEq : p + d = (J + 1) * b + I * a := by rw [Int.add_mul, Int.one_mul]; omega
      have onlyB : ∀ y, S.Atom y → S.Uses (mult b (βb + 1)) y → y = b ∨ y = a := fun y hy uy =>
        (updOnly y hy (S.critSubUses124 hb hgt (S.scaleMem ha.1 hI0) hpdEq uy)).symm
      have eq := S.critTwo124 hb ha (Ne.symm ab) cb ca onlyB
      rw [← eq] at uCaX
      rcases onlyB x hx uCaX with h | h <;> omega
    · omega
  -- C_b uses x, and ¬Uses (p+c) x, so L + 1 ≤ βb, i.e., L ≤ J
  have uCbX : S.Uses (mult b (βb + 1)) x := by
    have eqB : mult b (βb + 1) = (J + 2) * b := by rw [multValue b (βb + 1), hJ2eq]
    rw [eqB]
    exact S.usesOfScale124 hx he1 (S.add (S.scaleMem ha.1 (n := (βa : Int) - I) (by omega)) hd.1) (by omega)
  have hLleJ : L ≤ J := by
    by_cases hgt : J + 1 ≤ L
    · exfalso
      have hpcEq : p + c = (L + 1) * b + M * d := by rw [Int.add_mul, Int.one_mul]; omega
      exact npcX (S.critSubUses124 hb (by omega : ((βb + 1 : Nat) : Int) ≤ L + 1)
        (S.scaleMem hd.1 hM0) hpcEq uCbX)
    · omega
  -- (M + 1)*d = I*a + (J - L)*b + c ⇒ M = βd and C_d uses a or b
  have hM1Eq : (M + 1) * d = I * a + (J - L) * b + c := by
    have : Paired124.W x k a b c + d = Paired124.W x k a b d + c := by unfold Paired124.W; omega
    rw [hWcW, hWdW] at this
    rw [Int.add_mul, Int.sub_mul, Int.one_mul]; omega
  obtain ⟨βd, hβd1, cd⟩ := S.critExistsNat124 hd hc cne
  have hM1ge : ((βd + 1 : Nat) : Int) ≤ M + 1 := by
    have uc : S.Uses ((M + 1) * d) c :=
      S.usesOfAdd124 (S.add (S.scaleMem ha.1 hI0) (S.scaleMem hb.1 (n := J - L) (by omega))) hM1Eq
    exact S.critGeOfUses124 hd hc cne cd (by omega) uc
  have hMle : M ≤ (βd : Int) := by
    by_cases hge : ((βd + 1 : Nat) : Int) ≤ M
    · exfalso
      have hpcEq : p + c = M * d + (L + 1) * b := by rw [Int.add_mul, Int.one_mul]; omega
      have onlyD : ∀ y, S.Atom y → S.Uses (mult d (βd + 1)) y → y = d ∨ y = b := fun y hy uy =>
        (upcOnly y hy (S.critSubUses124 hd hge (S.scaleMem hb.1 (n := L + 1) (by omega)) hpcEq uy)).symm
      have eq := S.critTwo124 hd hb (Ne.symm bd) cd cb onlyD
      exact hCbNotBD (fun y hy uy => (onlyD y hy (eq ▸ uy)).symm)
    · omega
  have hMeq : M = (βd : Int) := by omega
  have hCdEq : mult d (βd + 1) = I * a + (J - L) * b + c := by
    rw [multValue d (βd + 1), Int.natCast_add, Int.natCast_one, ← hMeq]; exact hM1Eq
  have hCdNotCD : ¬ ∀ y, S.Atom y → S.Uses (mult d (βd + 1)) y → y = d ∨ y = c := by
    intro onlyCD
    by_cases hIpos : 1 ≤ I
    · have ua : S.Uses (mult d (βd + 1)) a :=
        S.usesOfScale124 ha hIpos (S.add (S.scaleMem hb.1 (n := J - L) (by omega)) hc.1) (by rw [hCdEq]; omega)
      rcases onlyCD a ha ua with h | h <;> omega
    · by_cases hJLpos : 1 ≤ J - L
      · have ub : S.Uses (mult d (βd + 1)) b :=
          S.usesOfScale124 hb hJLpos (S.add (S.scaleMem ha.1 hI0) hc.1) (by rw [hCdEq]; omega)
        rcases onlyCD b hb ub with h | h <;> omega
      · -- I = 0 and J = L ⇒ (M + 1)*d = c with M + 1 ≥ 2, contradicting atomicity of c!
        have hcEq : c = d + M * d := by
          have hIeq : I = 0 := by omega
          have hJLeq : J - L = 0 := by omega
          rw [hJLeq, hIeq] at hM1Eq; simp at hM1Eq
          rw [Int.add_mul, Int.one_mul] at hM1Eq; omega
        have hMdPos : 0 < M * d := by
          have := Int.mul_le_mul_of_nonneg_right hM1 (by have := hd.2.1; omega : (0 : Int) ≤ d)
          simp at this; have := hd.2.1; omega
        exact S.atomNoSum124 hc hd.1 (S.scaleMem hd.1 hM0) hd.2.1 hMdPos hcEq
  -- Finally, p+x = P0*c + Q*d gives (P0+1)*c = x + (L+1)*b + (M-Q)*d ⇒ forbid2_124!
  obtain ⟨βc, hβc1, cc⟩ := S.critExistsNat124 hc ha ac
  obtain ⟨P0, Q, hP0pos, hP0le, hQpos, hQle, hpxEq⟩ :=
    pxStrictCD124 P cc cd upxC upxD upxOnly hCdNotCD
  have hCcEq : (P0 + 1) * c = x + (L + 1) * b + (M - Q) * d := by
    have hA := P.hA
    have hAc : mult x k + c = a + (L + 1) * b + M * d := by
      have : mult x k + c = a + b + Paired124.W x k a b c := by unfold Paired124.W; omega
      rw [hWcW] at this; rw [Int.add_mul, Int.one_mul]; omega
    simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at hAc ⊢
    omega
  have hP0ge : ((βc + 1 : Nat) : Int) ≤ P0 + 1 := by
    have ub : S.Uses ((P0 + 1) * c) b :=
      S.usesOfScale124 hb (c := L + 1) (by omega)
        (S.add hx.1 (S.scaleMem hd.1 (n := M - Q) (by omega))) (by omega)
    exact S.critGeOfUses124 hc hb bc cc (by omega) ub
  have hP0eq : P0 = (βc : Int) := by omega
  have hCcNotCX : ¬ ∀ y, S.Atom y → S.Uses (mult c (βc + 1)) y → y = c ∨ y = x := by
    intro onlyCX
    have ub : S.Uses (mult c (βc + 1)) b := by
      have mv : mult c (βc + 1) = (P0 + 1) * c := by
        rw [multValue c (βc + 1), Int.natCast_add, Int.natCast_one, ← hP0eq]
      rw [mv]
      exact S.usesOfScale124 hb (c := L + 1) (by omega)
        (S.add hx.1 (S.scaleMem hd.1 (n := M - Q) (by omega))) (by omega)
    rcases onlyCX b hb ub with h | h <;> omega
  exact forbid2_124 P cc hQpos (hP0eq ▸ hpxEq) uqaC uqaX uqaOnly hCcNotCX npbD

/-- **E88 `paired_close` §4**: case `Uses (q+c) b` (under `¬Uses (p+c) a` and config (1)). -/
private theorem caseHasB124 {l g : List Int} {p q x a b c d : Int} {k : Nat}
    (P : S.Paired124 l g p q x a b c d k)
    (nwcX : ¬ S.Uses (Paired124.W x k a b c) x)
    (nwdX : ¬ S.Uses (Paired124.W x k a b d) x)
    (npcA : ¬ S.Uses (p + c) a) (uqcB : S.Uses (q + c) b)
    (npbD : ¬ S.Uses (p + b) d) (nqaD : ¬ S.Uses (q + a) d)
    (nwdC : ¬ S.Uses (Paired124.W x k a b d) c) : False := by
  have ⟨hx, ha, hb, hc, hd⟩ := (⟨P.fr.ha, P.fr.hx, P.fr.hi, P.fr.hj, P.fr.hk⟩ :
    S.Atom x ∧ S.Atom a ∧ S.Atom b ∧ S.Atom c ∧ S.Atom d)
  have ⟨⟨xa, xb, xc, xd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cne⟩ := P.neAtoms
  have ⟨epd, eqd, _⟩ := P.wRel d
  have ⟨wmd, wpd, nud⟩ := P.wProps hd (Ne.symm xd) (Ne.symm ad) (Ne.symm bd)
  have ⟨uxa, uxb⟩ := P.critXUsesAB
  -- U(p+b) = {a, x}
  have npbC : ¬ S.Uses (p + b) c := fun u => P.noBothUses (Ne.symm bc) u uqcB
  have npbB : ¬ S.Uses (p + b) b := S.noLoop P.hp.1 b
  have ndPb : [b, c, d, a, x].Nodup := by
    simp [xa, xb, xc, xd, ab, ac, ad, bc, bd, cne, Ne.symm xa, Ne.symm xb, Ne.symm xc, Ne.symm xd,
      Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cne]
  obtain ⟨upbA, upbX, upbOnly⟩ :=
    P.twoSupportOfForbid ndPb (P.covFrame (by intro z; simp; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp)))
      (P.occGeTwoP hb (Ne.symm ab)) npbB npbC npbD
  -- U(q+a) = {c, x}
  have nqaB : ¬ S.Uses (q + a) b := fun u => P.noBothUses ab upbA u
  have nqaA : ¬ S.Uses (q + a) a := S.noLoop P.hq.1 a
  have ndQa : [a, b, d, c, x].Nodup := by
    simp [xa, xb, xc, xd, ab, ac, ad, bc, bd, cne, Ne.symm xa, Ne.symm xb, Ne.symm xc, Ne.symm xd,
      Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cne]
  obtain ⟨uqaC, uqaX, uqaOnly⟩ :=
    P.twoSupportOfForbid ndQa (P.covFrame (by intro z; simp; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp)))
      (P.occGeTwoQ ha ab) nqaA nqaB nqaD
  -- U(p+x) = {c, d} and U(q+x) = {c, d}
  have npxX : ¬ S.Uses (p + x) x := S.noLoop P.hp.1 x
  have npxA : ¬ S.Uses (p + x) a := fun u => P.noBothUses (Ne.symm xa) u uqaX
  have npxB : ¬ S.Uses (p + x) b := fun u => P.noBothUses (Ne.symm xb) u (S.atSingle P.hq.1 hb P.eb.2.2)
  obtain ⟨upxC, upxD, upxOnly⟩ :=
    P.twoSupportOfForbid P.fr.nd (P.covFrame (fun _ => Iff.rfl)) (P.occGeTwoP hx xa) npxX npxA npxB
  have nqxX : ¬ S.Uses (q + x) x := S.noLoop P.hq.1 x
  have nqxA : ¬ S.Uses (q + x) a := fun u => P.noBothUses xa (S.atSingle P.hp.1 ha P.ea.2.2) u
  have nqxB : ¬ S.Uses (q + x) b := fun u => P.noBothUses xb upbX u
  obtain ⟨uqxC, uqxD, _⟩ :=
    P.twoSupportOfForbid P.fr.nd (P.covFrame (fun _ => Iff.rfl)) (P.occGeTwoQ hx xb) nqxX nqxA nqxB
  -- External four returns do not use x
  have npcX : ¬ S.Uses (p + c) x := fun u => P.noBothUses xc u uqxC
  have npdX : ¬ S.Uses (p + d) x := fun u => P.noBothUses xd u uqxD
  have nqdX : ¬ S.Uses (q + d) x := fun u => P.noBothUses (Ne.symm xd) upxD u
  -- U(p+c) = {b, d}
  have npcC : ¬ S.Uses (p + c) c := S.noLoop P.hp.1 c
  have ndPc : [x, a, c, b, d].Nodup := by
    simp [xa, xb, xc, xd, ab, ac, ad, bc, bd, cne, Ne.symm xa, Ne.symm xb, Ne.symm xc, Ne.symm xd,
      Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cne]
  obtain ⟨upcB, upcD, upcOnly⟩ :=
    P.twoSupportOfForbid ndPc (P.covFrame (by intro z; simp; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp)))
      (P.occGeTwoP hc (Ne.symm ac)) npcX npcA npcC
  -- p+b = D_a + e*x, 1 ≤ e < k, C_a = b + (k-e)*x
  obtain ⟨βa, hβa1, ca⟩ := S.critExistsNat124 ha hb (Ne.symm ab)
  obtain ⟨r, e, hr0, he0, hpbW⟩ := rowWordAny (S := S) (P.hp.1.2 b hb.1 hb.2.1) upbOnly
  have npureA := S.noPureWithX124 hx ha hb ha (Ne.symm xa) (Ne.symm xb) ab (Ne.symm xa)
    P.critX ca uxa uxb (fun z hz uz => (upbOnly z hz uz).symm) upbX upbA
  have hr1 : 1 ≤ r := by
    by_cases h0 : r = 0
    · exfalso; rw [h0, Int.zero_mul, Int.zero_add] at hpbW; exact npureA.1 e hpbW he0
    · omega
  have he1 : 1 ≤ e := by
    by_cases h0 : e = 0
    · exfalso; rw [h0, Int.zero_mul, Int.add_zero] at hpbW; exact npureA.2 r hpbW hr0
    · omega
  have heLt : e < (k : Int) := by
    by_cases hge : (k : Int) ≤ e
    · exfalso
      have hA := P.hA; rw [multValue x k] at hA
      have hbEq : b = a + (r * a + (e - (k : Int)) * x) := by rw [Int.sub_mul]; omega
      have hpos : 0 < r * a + (e - (k : Int)) * x := by
        have h1 : 0 < r * a := by
          have := Int.mul_le_mul_of_nonneg_right hr1 (by have := ha.2.1; omega : (0 : Int) ≤ a)
          simp at this; have := ha.2.1; omega
        have h2 : 0 ≤ (e - (k : Int)) * x := Int.mul_nonneg (by omega) (by have := hx.2.1; omega)
        omega
      exact S.atomNoSum124 hb ha.1 (S.add (S.scaleMem ha.1 hr0) (S.scaleMem hx.1 (n := e - (k : Int)) (by omega)))
        ha.2.1 hpos hbEq
    · omega
  have hCaPre : (r + 1) * a = b + ((k : Int) - e) * x := by
    have hA := P.hA; rw [multValue x k] at hA
    rw [Int.add_mul, Int.sub_mul, Int.one_mul]; omega
  have hrGe : ((βa + 1 : Nat) : Int) ≤ r + 1 := by
    have ub : S.Uses ((r + 1) * a) b := S.usesOfAdd124 (S.scaleMem hx.1 (n := (k : Int) - e) (by omega)) (by omega)
    exact S.critGeOfUses124 ha hb (Ne.symm ab) ca (by omega) ub
  have hrLe : r ≤ (βa : Int) := by
    by_cases hge : ((βa + 1 : Nat) : Int) ≤ r
    · exfalso
      have onlyA : ∀ y, S.Atom y → S.Uses (mult a (βa + 1)) y → y = a ∨ y = x := fun y hy uy =>
        upbOnly y hy (S.critSubUses124 ha hge (S.scaleMem hx.1 he0) hpbW uy)
      have eq := S.critTwo124 ha hx (Ne.symm xa) ca P.critX onlyA
      rw [← eq] at uxb
      rcases onlyA b hb uxb with h | h <;> omega
    · omega
  have hrEq : r = (βa : Int) := by omega
  have hCaEq : mult a (βa + 1) = b + ((k : Int) - e) * x := by
    rw [multValue a (βa + 1), Int.natCast_add, Int.natCast_one, ← hrEq]; exact hCaPre
  have uCaX : S.Uses (mult a (βa + 1)) x :=
    S.usesOfScale124 hx (c := (k : Int) - e) (by omega) hb.1 (by rw [hCaEq]; omega)
  -- Take a word W_d = I*a + J*b
  have onlyWd : ∀ z, S.Atom z → S.Uses (Paired124.W x k a b d) z → z = a ∨ z = b := by
    intro z hz uz
    rcases P.fr.gen z hz with rfl | rfl | rfl | rfl | rfl
    · exact .inr rfl
    · exact absurd uz nwdX
    · exact .inl rfl
    · exact absurd uz nwdC
    · exact absurd uz nud
  obtain ⟨I, J, hI0, hJ0, hWdW⟩ := rowWordAny (S := S) wmd onlyWd
  -- I + 1 ≤ βa (since q+d = (I+1)*a + J*b does not use x while C_a uses x)
  have hIlt : I + 1 ≤ (βa : Int) := by
    by_cases hge : ((βa + 1 : Nat) : Int) ≤ I + 1
    · exfalso
      have eq : q + d = (I + 1) * a + J * b := by rw [Int.add_mul, Int.one_mul]; omega
      exact nqdX (S.critSubUses124 ha hge (S.scaleMem hb.1 hJ0) eq uCaX)
    · omega
  -- (J + 2)*b = (βa - I)*a + e*x + d
  have hJ2Eq : (J + 2) * b = ((βa : Int) - I) * a + e * x + d := by
    rw [hrEq] at hpbW
    rw [Int.add_mul, Int.sub_mul]
    have : (p + b) + d = (p + d) + b := by omega
    omega
  obtain ⟨βb, hβb1, cb⟩ := S.critExistsNat124 hb ha ab
  have hJ2ge : ((βb + 1 : Nat) : Int) ≤ J + 2 := by
    have ud : S.Uses ((J + 2) * b) d :=
      S.usesOfAdd124 (S.add (S.scaleMem ha.1 (n := (βa : Int) - I) (by omega)) (S.scaleMem hx.1 he0)) hJ2Eq
    exact S.critGeOfUses124 hb hd (Ne.symm bd) cb (by omega) ud
  -- ¬(U(C_b) ⊆ {b, d})
  have hCbNotBD : ¬ ∀ y, S.Atom y → S.Uses (mult b (βb + 1)) y → y = b ∨ y = d := by
    intro onlyBD
    by_cases hgt : ((βb + 1 : Nat) : Int) ≤ J + 1
    · obtain ⟨y, hy, yne, uy⟩ := S.critUsesOther124 hb cb
      have yD : y = d := by rcases onlyBD y hy uy with h | h; exact absurd h yne; exact h
      subst y
      have hpdEq : p + d = (J + 1) * b + I * a := by rw [Int.add_mul, Int.one_mul]; omega
      exact S.noLoop P.hp.1 d (S.critSubUses124 hb hgt (S.scaleMem ha.1 hI0) hpdEq uy)
    · have eqB : mult b (βb + 1) = (J + 2) * b := by
        rw [multValue b (βb + 1)]; congr 1; omega
      have uxB : S.Uses (mult b (βb + 1)) x := by
        rw [eqB]
        exact S.usesOfScale124 hx he1 (S.add (S.scaleMem ha.1 (n := (βa : Int) - I) (by omega)) hd.1) (by omega)
      rcases onlyBD x hx uxB with h | h <;> omega
  exact caseHasBTail124 P nwcX npcA npbD npcX npdX uqaC uqaX uqaOnly upxC upxD upxOnly
    upcD upcOnly ca cb uCaX he1 hI0 hJ0 hWdW hIlt hJ2Eq hJ2ge hCbNotBD

/-- **E88 `paired_close` + E120-P**: a single-column paired-cell configuration is impossible. -/
theorem pairedFalse124 {l g : List Int} {p q x a b c d : Int} {k : Nat}
    (P : S.Paired124 l g p q x a b c d k) : False := by
  -- First orient by swapCD and swapPQ so that ¬Uses (p+c) a
  suffices hOriented : ∀ {p0 q0 a0 b0 c0 d0 : Int}
      (P0 : S.Paired124 l g p0 q0 x a0 b0 c0 d0 k), ¬ S.Uses (p0 + c0) a0 → False by
    by_cases h1 : S.Uses (p + c) a
    · by_cases h2 : S.Uses (q + c) b
      · by_cases h3 : S.Uses (p + d) a
        · by_cases h4 : S.Uses (q + d) b
          · -- All four hold ⇒ U(q+a) ⊆ {b, x} and U(p+b) ⊆ {a, x} ⇒ contradiction!
            have ⟨hx, ha, hb, hc, hd⟩ := (⟨P.fr.ha, P.fr.hx, P.fr.hi, P.fr.hj, P.fr.hk⟩ :
              S.Atom x ∧ S.Atom a ∧ S.Atom b ∧ S.Atom c ∧ S.Atom d)
            have ⟨⟨xa, xb, xc, xd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cne⟩ := P.neAtoms
            have nqaC : ¬ S.Uses (q + a) c := fun u => P.noBothUses ac h1 u
            have nqaD : ¬ S.Uses (q + a) d := fun u => P.noBothUses ad h3 u
            have nqaA : ¬ S.Uses (q + a) a := S.noLoop P.hq.1 a
            have ndQa : [a, c, d, b, x].Nodup := by
              simp [xa, xb, xc, xd, ab, ac, ad, bc, bd, cne, Ne.symm xa, Ne.symm xb, Ne.symm xc,
                Ne.symm xd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cne]
            obtain ⟨uqaB, _, _⟩ :=
              P.twoSupportOfForbid ndQa (P.covFrame (by intro z; simp; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp)))
                (P.occGeTwoQ ha ab) nqaA nqaC nqaD
            have npbC : ¬ S.Uses (p + b) c := fun u => P.noBothUses (Ne.symm bc) u h2
            have npbD : ¬ S.Uses (p + b) d := fun u => P.noBothUses (Ne.symm bd) u h4
            have npbB : ¬ S.Uses (p + b) b := S.noLoop P.hp.1 b
            have ndPb : [b, c, d, a, x].Nodup := by
              simp [xa, xb, xc, xd, ab, ac, ad, bc, bd, cne, Ne.symm xa, Ne.symm xb, Ne.symm xc,
                Ne.symm xd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cne]
            obtain ⟨upbA, _, _⟩ :=
              P.twoSupportOfForbid ndPb (P.covFrame (by intro z; simp; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp)))
                (P.occGeTwoP hb (Ne.symm ab)) npbB npbC npbD
            exact P.noBothUses ab upbA uqaB
          · exact hOriented P.swapPQ.swapCD h4
        · exact hOriented P.swapCD h3
      · exact hOriented P.swapPQ h2
    · exact hOriented P h1
  -- Now oriented: ¬Uses (p0 + c0) a0
  intro p0 q0 a0 b0 c0 d0 P0 npcA
  have nwcX : ¬ S.Uses (Paired124.W x k a0 b0 c0) x := noXInWc124 P0
  have nwdX : ¬ S.Uses (Paired124.W x k a0 b0 d0) x := noXInWd124 P0
  have ⟨hx, ha, hb, hc, hd⟩ := (⟨P0.fr.ha, P0.fr.hx, P0.fr.hi, P0.fr.hj, P0.fr.hk⟩ :
    S.Atom x ∧ S.Atom a0 ∧ S.Atom b0 ∧ S.Atom c0 ∧ S.Atom d0)
  have ⟨⟨xa, xb, xc, xd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cne⟩ := P0.neAtoms
  have ⟨epc, eqc, _⟩ := P0.wRel c0
  have ⟨epd, eqd, _⟩ := P0.wRel d0
  have ⟨wmc, wpc, nuc⟩ := P0.wProps hc (Ne.symm xc) (Ne.symm ac) (Ne.symm bc)
  have ⟨wmd, wpd, nud⟩ := P0.wProps hd (Ne.symm xd) (Ne.symm ad) (Ne.symm bd)
  have ⟨uxa, uxb⟩ := P0.critXUsesAB
  have nwcA : ¬ S.Uses (Paired124.W x k a0 b0 c0) a0 := fun u =>
    npcA (by unfold Uses at u ⊢; exact S.via (S.add hb.1 u) (by omega))
  -- 1. Uses (p0 + c0) d0 (else W_c is a pure power of b0 and U(p0+c0) = {b0, x})
  have upcD : S.Uses (p0 + c0) d0 := by
    by_cases h : S.Uses (p0 + c0) d0; exact h
    exfalso
    have nwcD : ¬ S.Uses (Paired124.W x k a0 b0 c0) d0 := fun u =>
      h (by unfold Uses at u ⊢; exact S.via (S.add hb.1 u) (by omega))
    have sglWc : S.Single (Paired124.W x k a0 b0 c0) b0 := by
      intro z hz uz
      rcases P0.fr.gen z hz with rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact absurd uz nwcX
      · exact absurd uz nwcA
      · exact absurd uz nuc
      · exact absurd uz nwcD
    obtain ⟨m, hWcM⟩ := S.onlyMult wmc sglWc
    have npcC : ¬ S.Uses (p0 + c0) c0 := S.noLoop P0.hp.1 c0
    have ndPc : [a0, c0, d0, b0, x].Nodup := by
      simp [xa, xb, xc, xd, ab, ac, ad, bc, bd, cne, Ne.symm xa, Ne.symm xb, Ne.symm xc,
        Ne.symm xd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cne]
    obtain ⟨upcB, upcX, upcOnly⟩ :=
      P0.twoSupportOfForbid ndPc (P0.covFrame (by intro z; simp; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp)))
        (P0.occGeTwoP hc (Ne.symm ac)) npcA npcC h
    obtain ⟨βb, _, cb⟩ := S.critExistsNat124 hb ha ab
    have npure := S.noPureWithX124 hx ha hb hb (Ne.symm xa) (Ne.symm xb) ab (Ne.symm xb)
      P0.critX cb uxa uxb (fun z hz uz => (upcOnly z hz uz).symm) upcX upcB
    have eqB : p0 + c0 = ((m + 1 : Nat) : Int) * b0 := by
      rw [epc, hWcM, multValue b0 m, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
      omega
    exact npure.2 ((m + 1 : Nat) : Int) eqB (by omega)
  -- 2. ¬Uses (q0 + d0) c0, hence ¬Uses W_d c0
  have nqdC : ¬ S.Uses (q0 + d0) c0 := fun u => P0.noBothUses (Ne.symm cne) upcD u
  have nwdC : ¬ S.Uses (Paired124.W x k a0 b0 d0) c0 := fun u =>
    nqdC (by unfold Uses at u ⊢; exact S.via (S.add ha.1 u) (by omega))
  -- 3. Uses (q0 + d0) b0 (else W_d is a pure power of a0 and U(q0+d0) = {a0, x})
  have uqdB : S.Uses (q0 + d0) b0 := by
    by_cases h : S.Uses (q0 + d0) b0; exact h
    exfalso
    have nwdB : ¬ S.Uses (Paired124.W x k a0 b0 d0) b0 := fun u =>
      h (by unfold Uses at u ⊢; exact S.via (S.add ha.1 u) (by omega))
    have sglWd : S.Single (Paired124.W x k a0 b0 d0) a0 := by
      intro z hz uz
      rcases P0.fr.gen z hz with rfl | rfl | rfl | rfl | rfl
      · exact absurd uz nwdB
      · exact absurd uz nwdX
      · rfl
      · exact absurd uz nwdC
      · exact absurd uz nud
    obtain ⟨m, hWdM⟩ := S.onlyMult wmd sglWd
    have nqdD : ¬ S.Uses (q0 + d0) d0 := S.noLoop P0.hq.1 d0
    have ndQd : [b0, c0, d0, a0, x].Nodup := by
      simp [xa, xb, xc, xd, ab, ac, ad, bc, bd, cne, Ne.symm xa, Ne.symm xb, Ne.symm xc,
        Ne.symm xd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cne]
    obtain ⟨uqdA, uqdX, uqdOnly⟩ :=
      P0.twoSupportOfForbid ndQd (P0.covFrame (by intro z; simp; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp)))
        (P0.occGeTwoQ hd (Ne.symm bd)) h nqdC nqdD
    obtain ⟨βa, _, ca⟩ := S.critExistsNat124 ha hb (Ne.symm ab)
    have npure := S.noPureWithX124 hx ha hb ha (Ne.symm xa) (Ne.symm xb) ab (Ne.symm xa)
      P0.critX ca uxa uxb (fun z hz uz => (uqdOnly z hz uz).symm) uqdX uqdA
    have eqA : q0 + d0 = ((m + 1 : Nat) : Int) * a0 := by
      rw [eqd, hWdM, multValue a0 m, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
      omega
    exact npure.2 ((m + 1 : Nat) : Int) eqA (by omega)
  -- 4. Uses (p0 + d0) a0 (else W_d and W_c are both pure powers of b0 ⇒ d0 - c0 = m*b0!)
  have updA : S.Uses (p0 + d0) a0 := by
    by_cases h : S.Uses (p0 + d0) a0; exact h
    exfalso
    have nwdA : ¬ S.Uses (Paired124.W x k a0 b0 d0) a0 := fun u =>
      h (by unfold Uses at u ⊢; exact S.via (S.add hb.1 u) (by omega))
    have sglWd : S.Single (Paired124.W x k a0 b0 d0) b0 := by
      intro z hz uz
      rcases P0.fr.gen z hz with rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact absurd uz nwdX
      · exact absurd uz nwdA
      · exact absurd uz nwdC
      · exact absurd uz nud
    obtain ⟨m1, hWdM⟩ := S.onlyMult wmd sglWd
    have updC : S.Uses (p0 + d0) c0 := by
      by_cases hc' : S.Uses (p0 + d0) c0; exact hc'
      exfalso
      have npdD : ¬ S.Uses (p0 + d0) d0 := S.noLoop P0.hp.1 d0
      have ndPd : [a0, c0, d0, b0, x].Nodup := by
        simp [xa, xb, xc, xd, ab, ac, ad, bc, bd, cne, Ne.symm xa, Ne.symm xb, Ne.symm xc,
          Ne.symm xd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cne]
      obtain ⟨updB, updX, updOnly⟩ :=
        P0.twoSupportOfForbid ndPd (P0.covFrame (by intro z; simp; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp)))
          (P0.occGeTwoP hd (Ne.symm ad)) h hc' npdD
      obtain ⟨βb, _, cb⟩ := S.critExistsNat124 hb ha ab
      have npure := S.noPureWithX124 hx ha hb hb (Ne.symm xa) (Ne.symm xb) ab (Ne.symm xb)
        P0.critX cb uxa uxb (fun z hz uz => (updOnly z hz uz).symm) updX updB
      have eqB : p0 + d0 = ((m1 + 1 : Nat) : Int) * b0 := by
        rw [epd, hWdM, multValue b0 m1, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
        omega
      exact npure.2 ((m1 + 1 : Nat) : Int) eqB (by omega)
    have nqcD : ¬ S.Uses (q0 + c0) d0 := fun u => P0.noBothUses cne updC u
    have nwcD : ¬ S.Uses (Paired124.W x k a0 b0 c0) d0 := fun u =>
      nqcD (by unfold Uses at u ⊢; exact S.via (S.add ha.1 u) (by omega))
    have sglWc : S.Single (Paired124.W x k a0 b0 c0) b0 := by
      intro z hz uz
      rcases P0.fr.gen z hz with rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact absurd uz nwcX
      · exact absurd uz nwcA
      · exact absurd uz nuc
      · exact absurd uz nwcD
    obtain ⟨m2, hWcM⟩ := S.onlyMult wmc sglWc
    have diffEq : d0 - c0 = ((m1 : Int) - (m2 : Int)) * b0 := by
      unfold Paired124.W at hWdM hWcM
      rw [multValue b0 m1] at hWdM; rw [multValue b0 m2] at hWcM
      rw [Int.sub_mul]; omega
    exact S.atomNoDiffMult124 hd hc hb (Ne.symm cne) diffEq
  -- 5. Equation (1): ¬Uses (p0 + b0) d0 and ¬Uses (q0 + a0) d0
  have npbD : ¬ S.Uses (p0 + b0) d0 := fun u => P0.noBothUses (Ne.symm bd) u uqdB
  have nqaD : ¬ S.Uses (q0 + a0) d0 := fun u => P0.noBothUses ad updA u
  -- 6. Split on Uses (q0 + c0) b0
  by_cases hqcb : S.Uses (q0 + c0) b0
  · exact caseHasB124 P0 nwcX nwdX npcA hqcb npbD nqaD nwdC
  · exact caseNoB124 P0 nwcX nwdX npcA hqcb updA uqdB npbD nqaD nwdC

end
end P20.NS
