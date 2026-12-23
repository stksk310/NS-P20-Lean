module

public import P20.SingleCell.Base124

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable {S : NS}

/-!
# E124P Ext124: External residue cannot use `x` (E88 paired_x_v3 + E120-P)

Proves `noXInWd124`: in `Paired124 l g p q x a b c d k`, `¬ S.Uses (W x k a b d) x`
(and by `swapCD`, `¬ S.Uses (W x k a b c) x`).
-/

private theorem maxExistsInt124 (P : Int → Prop) (B : Nat)
    (h0 : ∃ r : Int, 0 ≤ r ∧ r ≤ (B : Int) ∧ P r) :
    ∃ R : Int, 0 ≤ R ∧ P R ∧ ∀ R' : Int, R < R' → R' ≤ (B : Int) → ¬ P R' := by
  induction B with
  | zero =>
    obtain ⟨r, hr0, hrB, hPr⟩ := h0
    exact ⟨0, by omega, (by omega : r = 0) ▸ hPr, fun R' h1 h2 => by omega⟩
  | succ B ih =>
    by_cases htop : P ((B + 1 : Nat) : Int)
    · exact ⟨((B + 1 : Nat) : Int), by omega, htop, fun R' h1 h2 => by omega⟩
    · obtain ⟨r, hr0, hrB, hPr⟩ := h0
      have hrle : r ≤ (B : Int) := by
        by_cases eq : r = ((B + 1 : Nat) : Int)
        · exact absurd (eq ▸ hPr) htop
        · omega
      obtain ⟨R, hR0, hPR, hmax⟩ := ih ⟨r, hr0, hrle, hPr⟩
      refine ⟨R, hR0, hPR, fun R' h1 h2 hPR' => ?_⟩
      by_cases eq : R' = ((B + 1 : Nat) : Int)
      · exact htop (eq ▸ hPR')
      · exact hmax R' h1 (by omega) hPR'

private theorem extAlg124 {a b c d x L Wc mx : Int} {k βd : Nat}
    (h1 : a + (L + 1) * b = x + d)
    (h2 : mx = (L + 2) * b + Wc * c)
    (h3 : ((βd : Int) + 1) * d = ((k : Int) - 1) * x + L * b + c)
    (h4 : mx = ((k : Int) - 1) * x + 2 * x) :
    (Wc + 1) * c = 2 * a + ((βd : Int) - 1) * d := by
  simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at h1 h2 h3 h4 ⊢
  omega

private theorem extSubcaseA124 {l g : List Int} {p q x a b c d R M : Int} {k βd βc βa : Nat}
    (P : S.Paired124 l g p q x a b c d k) (hβd : 1 ≤ βd)
    (cd : S.Critical d (βd + 1)) (cc : S.Critical c (βc + 1)) (ca : S.Critical a (βa + 1))
    (hCx : mult x (k + 1) = a + (p + x))
    (hCxRM : mult x (k + 1) = R * a + M * c)
    (hCcEq : mult c (βc + 1) = 2 * a + ((βd : Int) - 1) * d)
    (hR2 : 2 ≤ R) (hM0 : 0 ≤ M)
    (upxC : S.Uses (p + x) c)
    (upxOnly : ∀ z, S.Atom z → S.Uses (p + x) z → z = a ∨ z = c)
    (hKcSub : ∀ r h, S.Entry r h c → h = b)
    (hTwo : ((βa + 1 : Nat) : Int) < R ∨ M = 0) : False := by
  have ⟨_, ha, hb, hc, hd⟩ := (⟨P.fr.ha, P.fr.hx, P.fr.hi, P.fr.hj, P.fr.hk⟩ :
    S.Atom x ∧ S.Atom a ∧ S.Atom b ∧ S.Atom c ∧ S.Atom d)
  have ⟨_, ⟨ab, ac, ad⟩, ⟨bc, _⟩, cne⟩ := P.neAtoms
  have ⟨_, ma, _, mc, md⟩ := P.memG
  have hRgt : ((βa + 1 : Nat) : Int) ≤ R - 1 := by
    rcases hTwo with h | h
    · omega
    · subst h
      have hpx : p + x = (R - 1) * a := by
        rw [hCx] at hCxRM; rw [Int.sub_mul, Int.one_mul]; simp at hCxRM; omega
      exact S.critGeOfUses124 ha hc (Ne.symm ac) ca (by omega) (hpx ▸ upxC)
  have onlyCa : ∀ y, S.Atom y → S.Uses (mult a (βa + 1)) y → y = a ∨ y = c := by
    intro y hy uy
    have hpx : p + x = (R - 1) * a + M * c := by
      rw [hCx] at hCxRM; rw [Int.sub_mul, Int.one_mul]; omega
    exact upxOnly y hy (S.critSubUses124 ha hRgt (S.scaleMem hc.1 hM0) hpx uy)
  have hCaCc : mult a (βa + 1) = mult c (βc + 1) :=
    S.critTwo124 ha hc ac ca cc onlyCa
  have hbd1 : βd = 1 := by
    by_cases h2 : 2 ≤ βd
    · exfalso
      have ud : S.Uses (mult c (βc + 1)) d :=
        S.usesOfScale124 hd (c := (βd : Int) - 1) (by omega) (S.scaleMem ha.1 (n := 2) (by omega))
          (by rw [hCcEq]; omega)
      rw [← hCaCc] at ud
      rcases onlyCa d hd ud with h1 | h1
      · exact ad h1.symm
      · exact cne h1.symm
    · omega
  have nKd : ¬ S.FullAt d := by
    rintro ⟨r, h, e⟩
    have five : S.Five := ⟨g, P.t.nd, P.t.len, P.t.atoms⟩
    have h2 := S.occupiedLong five P.t.asym P.t.complete P.t.big hd ⟨r, h, e⟩ cd
    omega
  have nKc : ¬ S.FullAt c := by
    rintro ⟨r, h, e⟩
    have hb' := hKcSub r h e
    subst h
    obtain ⟨hr, _, n, cc', er⟩ := (S.entryIff hc).mp e
    have hn : n = βc := Nat.succ.inj (S.criticalUnique cc' cc)
    subst n
    have ub : S.Uses (mult c (βc + 1)) b := by
      unfold Uses
      have : mult c (βc + 1) - b = r + c := by rw [nextMult]; omega
      rw [this]; exact hr.1.2 c hc.1 hc.2.1
    rw [← hCaCc] at ub
    rcases onlyCa b hb ub with h1 | h1
    · exact ab h1.symm
    · exact bc h1
  have nKa : ¬ S.FullAt a := by
    rintro ⟨r, h, e⟩
    obtain ⟨hr, hh, n, ca', er⟩ := (S.entryIff ha).mp e
    have hn : n = βa := Nat.succ.inj (S.criticalUnique ca' ca)
    subst n
    have uh : S.Uses (mult a (βa + 1)) h := by
      unfold Uses
      have : mult a (βa + 1) - h = r + a := by rw [nextMult]; omega
      rw [this]; exact hr.1.2 a ha.1 ha.2.1
    have hne : h ≠ a := fun hEq => by
      subst h; exact S.noLoop hr.1 a (S.atSingle hr.1 ha e.2.2)
    have hEqC : h = c := by rcases onlyCa h hh uh with h1 | h1; exact absurd h1 hne; exact h1
    subst h
    have eC : S.Entry r a c := by
      refine (S.entryIff hc).mpr ⟨hr, ha, βc, cc, ?_⟩
      have : mult a (βa + 1) = mult a βa + a := nextMult a βa
      have : mult c (βc + 1) = mult c βc + c := nextMult c βc
      omega
    exact nKc ⟨r, a, eC⟩
  obtain ⟨r2, hr2, nr2p, nr2q, _, _⟩ := S.thirdColour124 (r1 := p) (r2 := p) P.t
  obtain ⟨r3, hr3, nr3p, nr3q, nr32, nr32'⟩ := S.thirdColour124 (r1 := p) (r2 := r2) P.t
  have hsum := S.sumExclusiveThree124 (g := g) (r1 := p) (r2 := r2) (r3 := r3)
    ⟨nr2p, nr2q⟩ ⟨nr3p, nr3q⟩ ⟨nr32, nr32'⟩
  have ho1 := S.exclusiveOwned124 P.t P.nc P.hp
  have ho2 := S.exclusiveOwned124 P.t P.nc hr2
  have ho3 := S.exclusiveOwned124 P.t P.nc hr3
  have hle := S.fullAtBoundThreeEmpty124 P.t.nd P.t.len ma mc md ac ad cne nKa nKc nKd
  omega

private theorem extSubcaseB124 {l g : List Int} {p q x a b c d L R M Wc : Int} {k βd βc βa : Nat}
    (P : S.Paired124 l g p q x a b c d k)
    (hL : 0 ≤ L) (hβd : 1 ≤ βd)
    (cd : S.Critical d (βd + 1)) (cc : S.Critical c (βc + 1)) (ca : S.Critical a (βa + 1))
    (hWc : Paired124.W x k a b c = mult d βd)
    (hCd : mult d (βd + 1) = ((k : Int) - 1) * x + L * b + c)
    (hRel1 : a + (L + 1) * b = x + d)
    (hCx : mult x (k + 1) = a + (p + x))
    (hCxRM : mult x (k + 1) = R * a + M * c)
    (hCxTW : mult x (k + 1) = (L + 2) * b + Wc * c)
    (hWcEq : Wc = (βc : Int))
    (hpbEq : p + b + L * b = (R - 2) * a + d + M * c)
    (hR3 : 3 ≤ R) (hRba : R = ((βa + 1 : Nat) : Int)) (hM1 : 1 ≤ M)
    (upxOnly : ∀ z, S.Atom z → S.Uses (p + x) z → z = a ∨ z = c)
    (upcOnly : ∀ z, S.Atom z → S.Uses (p + c) z → z = b ∨ z = d)
    (hLpb : 1 ≤ L → S.Uses (p + b) a ∧ S.Uses (p + b) c)
    (hKcSub : ∀ r h, S.Entry r h c → h = b) : False := by
  have ⟨hx, ha, hb, hc, hd⟩ := (⟨P.fr.ha, P.fr.hx, P.fr.hi, P.fr.hj, P.fr.hk⟩ :
    S.Atom x ∧ S.Atom a ∧ S.Atom b ∧ S.Atom c ∧ S.Atom d)
  have ⟨⟨xa, xb, xc, xd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cne⟩ := P.neAtoms
  have ⟨mx, ma, mb, mc, md⟩ := P.memG
  have ⟨epc, eqc, efc⟩ := P.wRel c
  have hA := P.hA
  have hB := P.hB
  have hM0 : 0 ≤ M := by omega
  have upbC : S.Uses (p + b) c := by
    by_cases hLp : 1 ≤ L
    · exact (hLpb hLp).2
    · have hL0 : L = 0 := by omega
      rw [hL0, Int.zero_mul, Int.add_zero] at hpbEq
      exact S.usesOfScale124 hc hM1 (S.add (S.scaleMem ha.1 (n := R - 2) (by omega)) hd.1) (by omega)
  have nqcB : ¬ S.Uses (q + c) b := fun ub => P.noBothUses (Ne.symm bc) upbC ub
  have nKd : ¬ S.FullAt d := by
    rintro ⟨r, h, e⟩
    obtain ⟨hr, hh, n, cd', er⟩ := (S.entryIff hd).mp e
    have hn : n = βd := Nat.succ.inj (S.criticalUnique cd' cd)
    subst n
    have uh1 : S.Uses (p + c) h := by
      unfold Uses
      have : p + c - h = r + b := by omega
      rw [this]; exact hr.1.2 b hb.1 hb.2.1
    have hne : h ≠ d := fun hEq => by
      subst h; exact S.noLoop hr.1 d (S.atSingle hr.1 hd e.2.2)
    have hb' : h = b := by rcases upcOnly h hh uh1 with h1 | h1; exact h1; exact absurd h1 hne
    subst h
    have uh2 : S.Uses (q + c) b := by
      unfold Uses
      have : q + c - b = r + a := by omega
      rw [this]; exact hr.1.2 a ha.1 ha.2.1
    exact nqcB uh2
  have hKaSub : ∀ r h, S.Entry r h a → h = c := by
    intro r h e
    obtain ⟨hr, hh, n, ca', er⟩ := (S.entryIff ha).mp e
    have hn : n = βa := Nat.succ.inj (S.criticalUnique ca' ca)
    subst n
    have hpx : p + x = mult a βa + M * c := by
      rw [hCx] at hCxRM; rw [multValue a βa]; rw [hRba] at hCxRM
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul] at hCxRM; omega
    have uh : S.Uses (p + x) h := by
      unfold Uses
      have hpos : 0 < M * c := by
        have := Int.mul_le_mul_of_nonneg_right hM1 (by have := hc.2.1; omega : (0 : Int) ≤ c)
        simp at this; have := hc.2.1; omega
      exact S.via (hr.1.2 (M * c) (S.scaleMem hc.1 (n := M) (by omega)) hpos) (by omega)
    have hne : h ≠ a := fun hEq => by
      subst h; exact S.noLoop hr.1 a (S.atSingle hr.1 ha e.2.2)
    rcases upxOnly h hh uh with h1 | h1
    · exact absurd h1 hne
    · exact h1
  have kcBig : S.FullAt c → ∃ tp, S.P tp ∧ tp ≠ p ∧ tp ≠ S.F - p ∧
      4 ≤ S.occ g (tp + x) := by
    rintro ⟨r, h, e⟩
    have hb' := hKcSub r h e
    subst h
    obtain ⟨hr, _, n, cc', er⟩ := (S.entryIff hc).mp e
    have hn : n = βc := Nat.succ.inj (S.criticalUnique cc' cc)
    subst n
    let tp := S.F - r
    have htp : S.P tp := S.reflect P.t.asym hr
    have neP : tp ≠ p ∧ tp ≠ S.F - p := by
      constructor <;> intro hEq
      · have : r = q := by have := P.pq; omega
        subst r
        exact xc (P.onlyCol c hc (.inr ⟨b, e⟩)).symm
      · have : r = p := by omega
        subst r
        exact xc (P.onlyCol c hc (.inl ⟨b, e⟩)).symm
    have eqTpx : tp + x = (R - 2) * a + d + M * c + b := by
      have h1 : mult x (k + 1) = (L + 2) * b + mult c βc := by
        rw [hCxTW, hWcEq, multValue c βc]
      have h2 : mult x (k + 1) = p + a + x := by rw [nextMult]; omega
      have h3 : tp + x = p + b + L * b + b := by
        have := P.pq; have := P.hA; have := P.hB
        simp only [Int.add_mul, Int.one_mul] at h1 ⊢; omega
      omega
    have uA : S.Uses (tp + x) a :=
      S.usesOfScale124 ha (c := R - 2) (by omega)
        (S.add (S.add hd.1 (S.scaleMem hc.1 hM0)) hb.1) (by omega)
    have uD : S.Uses (tp + x) d :=
      S.usesOfAdd124 (S.add (S.add (S.scaleMem ha.1 (n := R - 2) (by omega)) (S.scaleMem hc.1 hM0)) hb.1)
        (by omega)
    have uC : S.Uses (tp + x) c :=
      S.usesOfScale124 hc hM1 (S.add (S.add (S.scaleMem ha.1 (n := R - 2) (by omega)) hd.1) hb.1) (by omega)
    have uB : S.Uses (tp + x) b :=
      S.usesOfAdd124 (S.add (S.add (S.scaleMem ha.1 (n := R - 2) (by omega)) hd.1) (S.scaleMem hc.1 hM0))
        (by omega)
    exact ⟨tp, htp, neP.1, neP.2, S.occGeFour124 P.t.nd ma mb mc md ab ac ad bc bd cne uA uB uC uD⟩
  have kaBig : S.FullAt a → ∃ zp u2, S.P zp ∧ zp ≠ p ∧ zp ≠ S.F - p ∧
      u2 ∈ g ∧ u2 ≠ x ∧ 3 ≤ S.occ g (zp + x) ∧ 3 ≤ S.occ g (zp + u2) := by
    rintro ⟨r, h, e⟩
    have hc' := hKaSub r h e
    subst h
    obtain ⟨hr, _, n, ca', er⟩ := (S.entryIff ha).mp e
    have hn : n = βa := Nat.succ.inj (S.criticalUnique ca' ca)
    subst n
    let zp := S.F - r
    have hzp : S.P zp := S.reflect P.t.asym hr
    have neP : zp ≠ p ∧ zp ≠ S.F - p := by
      constructor <;> intro hEq
      · have : r = q := by have := P.pq; omega
        subst r
        exact xa (P.onlyCol a ha (.inr ⟨c, e⟩)).symm
      · have : r = p := by omega
        subst r
        exact xa (P.onlyCol a ha (.inl ⟨c, e⟩)).symm
    have hDa : mult a βa = p + x - M * c := by
      rw [hCx] at hCxRM; rw [multValue a βa]; rw [hRba] at hCxRM
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul] at hCxRM; omega
    have hZpEq : zp = q - x + (M + 1) * c := by
      have := P.pq; rw [Int.add_mul, Int.one_mul]; omega
    have hZpx : zp + x = a + mult d βd + M * c := by
      rw [← hWc]; rw [Int.add_mul, Int.one_mul] at hZpEq; omega
    have u1A : S.Uses (zp + x) a :=
      S.usesOfAdd124 (S.add (S.mult_mem hd.1 βd) (S.scaleMem hc.1 hM0)) (by omega)
    have u1D : S.Uses (zp + x) d :=
      S.usesOfScale124 hd (c := (βd : Int)) (by omega) (S.add ha.1 (S.scaleMem hc.1 hM0))
        (by rw [hZpx, multValue d βd]; omega)
    have u1C : S.Uses (zp + x) c :=
      S.usesOfScale124 hc hM1 (S.add ha.1 (S.mult_mem hd.1 βd)) (by omega)
    have occ1 : 3 ≤ S.occ g (zp + x) :=
      S.occGeThree124 P.t.nd ma mc md ac ad cne u1A u1C u1D
    by_cases hLp : 1 ≤ L
    · have hZpd : zp + d = ((k : Int) - 2) * x + a + L * b + (M + 1) * c := by
        have h1 := hRel1
        rw [multValue x k] at hB
        simp only [Int.sub_mul, Int.add_mul, Int.one_mul] at h1 hZpEq ⊢; omega
      have hkm2 : 0 ≤ (k : Int) - 2 := by have := P.kGe; omega
      have u2A : S.Uses (zp + d) a :=
        S.usesOfAdd124 (S.add (S.add (S.scaleMem hx.1 hkm2) (S.scaleMem hb.1 hL))
          (S.scaleMem hc.1 (n := M + 1) (by omega))) (by omega)
      have u2B : S.Uses (zp + d) b :=
        S.usesOfScale124 hb hLp (S.add (S.add (S.scaleMem hx.1 hkm2) ha.1)
          (S.scaleMem hc.1 (n := M + 1) (by omega))) (by omega)
      have u2C : S.Uses (zp + d) c :=
        S.usesOfScale124 hc (c := M + 1) (by omega)
          (S.add (S.add (S.scaleMem hx.1 hkm2) ha.1) (S.scaleMem hb.1 hL)) (by omega)
      exact ⟨zp, d, hzp, neP.1, neP.2, md, Ne.symm xd, occ1,
        S.occGeThree124 P.t.nd ma mb mc ab ac bc u2A u2B u2C⟩
    · have hL0 : L = 0 := by omega
      have hZpb1 : zp + b = ((k : Int) - 1) * x + (M + 1) * c := by
        rw [multValue x k] at hB
        simp only [Int.sub_mul, Int.add_mul, Int.one_mul] at hZpEq ⊢; omega
      have hZpb2 : zp + b = mult d (βd + 1) + M * c := by
        rw [hCd, hL0, Int.zero_mul, Int.add_zero]
        simp only [Int.add_mul, Int.one_mul] at hZpb1 ⊢; omega
      have u2X : S.Uses (zp + b) x :=
        S.usesOfScale124 hx (c := (k : Int) - 1) (by have := P.kGe; omega)
          (S.scaleMem hc.1 (n := M + 1) (by omega)) hZpb1
      have u2C : S.Uses (zp + b) c :=
        S.usesOfScale124 hc (c := M + 1) (by omega)
          (S.scaleMem hx.1 (n := (k : Int) - 1) (by have := P.kGe; omega)) (by omega)
      have u2D : S.Uses (zp + b) d :=
        S.usesOfScale124 hd (c := ((βd + 1 : Nat) : Int)) (by omega)
          (S.scaleMem hc.1 hM0) (by rw [hZpb2, multValue d (βd + 1)])
      exact ⟨zp, b, hzp, neP.1, neP.2, mb, Ne.symm xb, occ1,
        S.occGeThree124 P.t.nd mx mc md xc xd cne u2X u2C u2D⟩
  have hoP := S.exclusiveOwned124 P.t P.nc P.hp
  by_cases hKc : S.FullAt c
  · obtain ⟨tp, htp, ntp1, ntp2, h4⟩ := kcBig hKc
    have hoT := S.exGeTwoOfFour124 P.t P.nc htp mx h4
    by_cases hKa : S.FullAt a
    · obtain ⟨zp, u2, hzp, nzp1, nzp2, mu2, u2x, h31, h32⟩ := kaBig hKa
      by_cases hsame : zp = tp ∨ zp = S.F - tp
      · have hoT3 := S.exGeThreeOfSameColour124 P.t P.nc htp hsame mx mu2 (Ne.symm u2x) h4 h32
        obtain ⟨r3, hr3, nr3p, nr3q, nr3t, nr3t'⟩ := S.thirdColour124 (r1 := p) (r2 := tp) P.t
        have ho3 := S.exclusiveOwned124 P.t P.nc hr3
        have hsum := S.sumExclusiveThree124 (g := g) (r1 := p) (r2 := tp) (r3 := r3)
          ⟨ntp1, ntp2⟩ ⟨nr3p, nr3q⟩ ⟨nr3t, nr3t'⟩
        have hle := S.fullAtBoundEmpty124 P.t.nd P.t.len md nKd
        omega
      · have hdiff : zp ≠ tp ∧ zp ≠ S.F - tp := ⟨fun h => hsame (.inl h), fun h => hsame (.inr h)⟩
        have hoZ := S.exGeTwoOfTwoThree124 P.t P.nc hzp mx mu2 (Ne.symm u2x) h31 h32
        have hsum := S.sumExclusiveThree124 (g := g) (r1 := p) (r2 := tp) (r3 := zp)
          ⟨ntp1, ntp2⟩ ⟨nzp1, nzp2⟩ hdiff
        have hle := S.fullAtBoundEmpty124 P.t.nd P.t.len md nKd
        omega
    · obtain ⟨r3, hr3, nr3p, nr3q, nr3t, nr3t'⟩ := S.thirdColour124 (r1 := p) (r2 := tp) P.t
      have ho3 := S.exclusiveOwned124 P.t P.nc hr3
      have hsum := S.sumExclusiveThree124 (g := g) (r1 := p) (r2 := tp) (r3 := r3)
        ⟨ntp1, ntp2⟩ ⟨nr3p, nr3q⟩ ⟨nr3t, nr3t'⟩
      have hle := S.fullAtBoundTwoEmpty124 P.t.nd P.t.len ma md ad hKa nKd
      omega
  · by_cases hKa : S.FullAt a
    · obtain ⟨zp, u2, hzp, nzp1, nzp2, mu2, u2x, h31, h32⟩ := kaBig hKa
      have hoZ := S.exGeTwoOfTwoThree124 P.t P.nc hzp mx mu2 (Ne.symm u2x) h31 h32
      obtain ⟨r3, hr3, nr3p, nr3q, nr3z, nr3z'⟩ := S.thirdColour124 (r1 := p) (r2 := zp) P.t
      have ho3 := S.exclusiveOwned124 P.t P.nc hr3
      have hsum := S.sumExclusiveThree124 (g := g) (r1 := p) (r2 := zp) (r3 := r3)
        ⟨nzp1, nzp2⟩ ⟨nr3p, nr3q⟩ ⟨nr3z, nr3z'⟩
      have hle := S.fullAtBoundTwoEmpty124 P.t.nd P.t.len mc md cne hKc nKd
      omega
    · obtain ⟨r2, hr2, nr2p, nr2q, _, _⟩ := S.thirdColour124 (r1 := p) (r2 := p) P.t
      obtain ⟨r3, hr3, nr3p, nr3q, nr32, nr32'⟩ := S.thirdColour124 (r1 := p) (r2 := r2) P.t
      have ho2 := S.exclusiveOwned124 P.t P.nc hr2
      have ho3 := S.exclusiveOwned124 P.t P.nc hr3
      have hsum := S.sumExclusiveThree124 (g := g) (r1 := p) (r2 := r2) (r3 := r3)
        ⟨nr2p, nr2q⟩ ⟨nr3p, nr3q⟩ ⟨nr32, nr32'⟩
      have hle := S.fullAtBoundThreeEmpty124 P.t.nd P.t.len ma mc md ac ad cne hKa hKc nKd
      omega

private theorem extTail124 {l g : List Int} {p q x a b c d L R M Wc : Int} {k βd βc : Nat}
    (P : S.Paired124 l g p q x a b c d k)
    (hL : 0 ≤ L) (hβd : 1 ≤ βd)
    (cd : S.Critical d (βd + 1)) (cc : S.Critical c (βc + 1))
    (hWc : Paired124.W x k a b c = mult d βd)
    (hCd' : mult d (βd + 1) = ((k : Int) - 1) * x + L * b + c)
    (hRel1' : a + (L + 1) * b = x + d)
    (hCx : mult x (k + 1) = a + (p + x))
    (hCxRM : mult x (k + 1) = R * a + M * c)
    (hCxTW' : mult x (k + 1) = (L + 2) * b + Wc * c)
    (hqxW : q + x = (L + 1) * b + Wc * c)
    (hpbEq : p + b + L * b = (R - 2) * a + d + M * c)
    (hWcCritEq : (Wc + 1) * c = 2 * a + ((βd : Int) - 1) * d)
    (hWcEq : Wc = (βc : Int))
    (hCcEq : mult c (βc + 1) = 2 * a + ((βd : Int) - 1) * d)
    (hR2 : 2 ≤ R) (hM0 : 0 ≤ M)
    (hRmax : ∀ R' : Int, R < R' → R' ≤ (mult x (k + 1)).toNat →
      ¬(2 ≤ R' ∧ ∃ M' : Int, 0 ≤ M' ∧ mult x (k + 1) = R' * a + M' * c))
    (upxC : S.Uses (p + x) c)
    (upxOnly : ∀ z, S.Atom z → S.Uses (p + x) z → z = a ∨ z = c)
    (uqxOnly : ∀ z, S.Atom z → S.Uses (q + x) z → z = b ∨ z = c)
    (uqaOnly : ∀ z, S.Atom z → S.Uses (q + a) z → z = c ∨ z = d)
    (upcOnly : ∀ z, S.Atom z → S.Uses (p + c) z → z = b ∨ z = d)
    (hLpb : 1 ≤ L → S.Uses (p + b) a ∧ S.Uses (p + b) c) : False := by
  have ⟨hx, ha, hb, hc, hd⟩ := (⟨P.fr.ha, P.fr.hx, P.fr.hi, P.fr.hj, P.fr.hk⟩ :
    S.Atom x ∧ S.Atom a ∧ S.Atom b ∧ S.Atom c ∧ S.Atom d)
  have ⟨⟨xa, xb, xc, xd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cne⟩ := P.neAtoms
  have hA := P.hA
  have hB := P.hB
  have hCxPos : 0 ≤ mult x (k + 1) := S.pos (S.mult_mem hx.1 (k + 1))
  -- 7. M ≤ Wc
  have hMleW : M ≤ Wc := by
    by_cases hgt : Wc < M
    · exfalso
      have hpxM : p + x = (R - 1) * a + M * c := by
        rw [hCx] at hCxRM; rw [Int.sub_mul, Int.one_mul]; omega
      have hpxSub : p + x = (R + 1) * a + (M - (Wc + 1)) * c + ((βd : Int) - 1) * d := by
        have hW' := hWcCritEq
        simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at hW' hpxM ⊢; omega
      by_cases hbd2 : 2 ≤ βd
      · have ud : S.Uses (p + x) d :=
          S.usesOfScale124 hd (c := (βd : Int) - 1) (by omega)
            (S.add (S.scaleMem ha.1 (n := R + 1) (by omega))
              (S.scaleMem hc.1 (n := M - (Wc + 1)) (by omega))) (by omega)
        rcases upxOnly d hd ud with h1 | h1
        · exact ad h1.symm
        · exact cne h1.symm
      · have hbd1 : (βd : Int) = 1 := by omega
        rw [hbd1] at hpxSub
        have hCx2 : mult x (k + 1) = (R + 2) * a + (M - (Wc + 1)) * c := by
          rw [hCx, hpxSub]; simp only [Int.sub_mul, Int.add_mul, Int.one_mul]; omega
        have ha1 : 1 ≤ a := ha.2.1
        have hcm0 : 0 ≤ (M - (Wc + 1)) * c := Int.mul_nonneg (by omega) (by have := hc.2.1; omega)
        have hR2le : R + 2 ≤ (R + 2) * a := by
          have := Int.mul_le_mul_of_nonneg_left ha1 (by omega : (0 : Int) ≤ R + 2)
          simp at this; omega
        exact hRmax (R + 2) (by omega) (by omega) ⟨by omega, M - (Wc + 1), by omega, hCx2⟩
    · omega
  -- 8. R*a = (L+2)*b + (Wc-M)*c, R ≥ α_a, and R ≥ 3
  have hRaEq : R * a = (L + 2) * b + (Wc - M) * c := by
    rw [hCxTW'] at hCxRM
    rw [Int.sub_mul]; omega
  obtain ⟨βa, hβa1, ca⟩ := S.critExistsNat124 ha hb (Ne.symm ab)
  have hRge : ((βa + 1 : Nat) : Int) ≤ R := by
    have ub : S.Uses (R * a) b :=
      S.usesOfScale124 hb (c := L + 2) (by omega) (S.scaleMem hc.1 (n := Wc - M) (by omega)) hRaEq
    exact S.critGeOfUses124 ha hb (Ne.symm ab) ca (by omega) ub
  have hR3 : 3 ≤ R := by
    by_cases h2 : R = 2
    · exfalso
      have h2a : 2 * a = (L + 2) * b + (Wc - M) * c := by rw [h2] at hRaEq; exact hRaEq
      by_cases hLp : 1 ≤ L
      · have upba := (hLpb hLp).1
        have hAb : mult x k + b = 2 * a + (p + b - a) := by omega
        have hAsub : mult x k = (L + 1) * b + (Wc - M) * c + (p + b - a) := by
          simp only [Int.add_mul, Int.one_mul] at h2a ⊢; omega
        have uAb : S.Uses (mult x k) b :=
          S.usesOfScale124 hb (c := L + 1) (by omega)
            (S.add (S.scaleMem hc.1 (n := Wc - M) (by omega)) upba) (by omega)
        exact xb (P.ea.2.2 b hb (by rw [hA]; exact uAb)).symm
      · have hL0 : L = 0 := by omega
        rw [hL0] at h2a
        by_cases hMW : M = Wc
        · rw [hMW] at h2a; simp at h2a; exact ab (by omega)
        · have uqab : S.Uses (q + a) b := by
            unfold Uses
            have hpW : S.mem (p + (Wc - M) * c) := by
              have h1 : S.mem (p + c) := P.hp.1.2 c hc.1 hc.2.1
              have h2' : S.mem ((Wc - M - 1) * c) := S.scaleMem hc.1 (by omega)
              exact S.via (S.add h1 h2') (by rw [Int.sub_mul, Int.one_mul]; omega)
            exact S.via hpW (by omega)
          rcases uqaOnly b hb uqab with h1 | h1
          · exact bc h1
          · exact bd h1
    · omega
  -- Helper: K_c ⊆ {b}
  have hKcSub : ∀ r h, S.Entry r h c → h = b := by
    intro r h e
    obtain ⟨hr, hh, n, cc', er⟩ := (S.entryIff hc).mp e
    have hn : n = βc := Nat.succ.inj (S.criticalUnique cc' cc)
    subst n
    have eq1 : q + x = (L + 1) * b + mult c βc := by
      rw [hqxW, hWcEq, multValue c βc]
    have uh : S.Uses (q + x) h := by
      unfold Uses
      have hpos : 0 < (L + 1) * b := by
        have := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ L + 1)
          (by have := hb.2.1; omega : (0 : Int) ≤ b)
        simp at this; have := hb.2.1; omega
      exact S.via (hr.1.2 ((L + 1) * b) (S.scaleMem hb.1 (by omega)) hpos) (by omega)
    rcases uqxOnly h hh uh with heq | heq
    · exact heq
    · exfalso; subst h; exact S.noLoop hr.1 c (S.atSingle hr.1 hc e.2.2)
  -- 9. Dispatch to Subcase A or Subcase B
  by_cases hTwo : ((βa + 1 : Nat) : Int) < R ∨ M = 0
  · exact extSubcaseA124 P hβd cd cc ca hCx hCxRM hCcEq hR2 hM0 upxC upxOnly hKcSub hTwo
  · exact extSubcaseB124 P hL hβd cd cc ca hWc hCd' hRel1' hCx hCxRM hCxTW' hWcEq
      hpbEq hR3 (by omega) (by omega) upxOnly upcOnly hLpb hKcSub

/-- Core elimination of `Uses (W x k a b d) x` once oriented so that
    `W_d = μ*x + L*b`, `W_c = D_d`, `U(p+x) = {a,c}`, `U(q+x) = {b,c}`, `U(q+a) = {c,d}`,
    and `U(p+c) = {b,d}`. -/
private theorem extClose124 {l g : List Int} {p q x a b c d μ L : Int} {k βd : Nat}
    (P : S.Paired124 l g p q x a b c d k)
    (hμ : 1 ≤ μ) (hL : 0 ≤ L) (hμk : μ < (k : Int))
    (hWd : Paired124.W x k a b d = μ * x + L * b)
    (hβd : 1 ≤ βd) (cd : S.Critical d (βd + 1))
    (hWc : Paired124.W x k a b c = mult d βd)
    (upxA : S.Uses (p + x) a) (upxC : S.Uses (p + x) c)
    (upxOnly : ∀ z, S.Atom z → S.Uses (p + x) z → z = a ∨ z = c)
    (uqxB : S.Uses (q + x) b) (_uqxC : S.Uses (q + x) c)
    (uqxOnly : ∀ z, S.Atom z → S.Uses (q + x) z → z = b ∨ z = c)
    (_uqaC : S.Uses (q + a) c) (uqaD : S.Uses (q + a) d)
    (uqaOnly : ∀ z, S.Atom z → S.Uses (q + a) z → z = c ∨ z = d)
    (_upcB : S.Uses (p + c) b) (_upcD : S.Uses (p + c) d)
    (upcOnly : ∀ z, S.Atom z → S.Uses (p + c) z → z = b ∨ z = d)
    (hLpb : 1 ≤ L → S.Uses (p + b) a ∧ S.Uses (p + b) c) : False := by
  have ⟨hx, ha, hb, hc, hd⟩ := (⟨P.fr.ha, P.fr.hx, P.fr.hi, P.fr.hj, P.fr.hk⟩ :
    S.Atom x ∧ S.Atom a ∧ S.Atom b ∧ S.Atom c ∧ S.Atom d)
  have ⟨⟨xa, xb, xc, xd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cne⟩ := P.neAtoms
  have ⟨epc, eqc, efc⟩ := P.wRel c
  have hA := P.hA
  have hB := P.hB
  have hCx : mult x (k + 1) = a + (p + x) := by rw [nextMult]; omega
  have hCxQ : mult x (k + 1) = b + (q + x) := by rw [nextMult]; omega
  have hCd : mult d (βd + 1) = μ * x + L * b + c := by
    rw [nextMult, ← hWc]
    unfold Paired124.W at hWd ⊢; omega
  have hRel1 : a + (L + 1) * b = ((k : Int) - μ) * x + d := by
    unfold Paired124.W at hWd
    rw [multValue x k] at hWd
    rw [Int.add_mul, Int.one_mul, Int.sub_mul]; omega
  -- 1. Choose maximal R ≥ 2 with mult x (k+1) = R*a + M*c, M ≥ 0
  have hR0 : ∃ R M : Int, 2 ≤ R ∧ 0 ≤ M ∧ mult x (k + 1) = R * a + M * c := by
    obtain ⟨X, I, hX, hI, e⟩ := usesWord (S := S) (P.hp.1.2 x hx.1 hx.2.1) ha upxOnly upxA
    refine ⟨X + 1, I, by omega, hI, ?_⟩
    rw [hCx, e, Int.add_mul, Int.one_mul]; omega
  have hCxPos : 0 ≤ mult x (k + 1) := S.pos (S.mult_mem hx.1 (k + 1))
  obtain ⟨R, hRnn, ⟨hR2, M, hM0, hCxRM⟩, hRmax⟩ :=
    maxExistsInt124 (fun r => 2 ≤ r ∧ ∃ M : Int, 0 ≤ M ∧ mult x (k + 1) = r * a + M * c)
      (mult x (k + 1)).toNat (by
        obtain ⟨R0, M0, h2, hm, e⟩ := hR0
        have ha1 : 1 ≤ a := ha.2.1
        have hc0 : 0 ≤ M0 * c := Int.mul_nonneg hm (by have := hc.2.1; omega)
        have hRa : R0 ≤ R0 * a := by
          have := Int.mul_le_mul_of_nonneg_left ha1 (by omega : (0 : Int) ≤ R0)
          simp at this; omega
        exact ⟨R0, by omega, by omega, h2, M0, hm, e⟩)
  -- 2. Representation of q+x and q+a
  obtain ⟨T0, Wc, hT0, hWc0, hqxW⟩ := usesWord (S := S) (P.hq.1.2 x hx.1 hx.2.1) hb uqxOnly uqxB
  let T : Int := T0 + 1
  have hT2 : 2 ≤ T := by omega
  have hCxTW : mult x (k + 1) = T * b + Wc * c := by
    rw [hCxQ, hqxW]; simp only [T, Int.add_mul, Int.one_mul]; omega
  obtain ⟨u, v, hu0, hv1, hqaW⟩ :=
    usesWord (S := S) (P.hq.1.2 a ha.1 ha.2.1) hd (fun z hz uz => (uqaOnly z hz uz).symm) uqaD
  have hvd1 : 1 ≤ u := hu0
  have huc0 : 0 ≤ v := hv1
  have hqaEq : q + a = v * c + u * d := by omega
  have nqaX : ¬ S.Uses (q + a) x := fun ux => by
    rcases uqaOnly x hx ux with h | h
    · exact xc h
    · exact xd h
  have huLe : u ≤ (βd : Int) := by
    by_cases hge : ((βd + 1 : Nat) : Int) ≤ u
    · exfalso
      have uCdx : S.Uses (mult d (βd + 1)) x :=
        S.usesOfScale124 hx hμ (S.add (S.scaleMem hb.1 hL) hc.1) (by omega)
      have := S.critSubUses124 hd (m := u) (u := v * c) (v := q + a) hge
        (S.scaleMem hc.1 huc0) (by omega) uCdx
      exact nqaX this
    · omega
  -- 3. Wc ≤ v
  have hWleV : Wc ≤ v := by
    by_cases hgt : v < Wc
    · exfalso
      have hFc : S.F + c = mult x k + mult d βd := by omega
      have hsub : S.mem (S.F + c - (x + u * d)) := by
        have h1 : S.mem (((k : Int) - 1) * x) := S.scaleMem hx.1 (by have := P.kGe; omega)
        have h2 : S.mem (((βd : Int) - u) * d) := S.scaleMem hd.1 (by omega)
        exact S.via (S.add h1 h2) (by
          rw [hFc, multValue x k, multValue d βd, Int.sub_mul, Int.sub_mul, Int.one_mul]; omega)
      have hxud : x + u * d = a + (T - 1) * b + (Wc - v) * c := by
        have hsum : q + a + x = q + x + a := by omega
        rw [hqaEq, hqxW] at hsum
        simp only [T, Int.add_mul, Int.one_mul, Int.sub_mul] at hsum ⊢
        omega
      have uC : S.Uses (x + u * d) c :=
        S.usesOfScale124 hc (c := Wc - v) (u := a + (T - 1) * b) (by omega)
          (S.add ha.1 (S.scaleMem hb.1 (by omega))) (by omega)
      exact S.gap (S.via (S.add hsub uC) (by omega))
    · omega
  -- 4. T ≤ L + 2
  have hTle : T ≤ L + 2 := by
    by_cases hgt : L + 2 < T
    · exfalso
      have nqaB : ¬ S.Uses (q + a) b := fun ub => by
        rcases uqaOnly b hb ub with h | h <;> omega
      have eqB : q + a = (T - (L + 2)) * b + (((k : Int) - μ - 1) * x + d + Wc * c) := by
        have h1 : q + a + x = q + x + a := by omega
        rw [hqxW] at h1
        simp only [T, Int.sub_mul, Int.add_mul, Int.one_mul] at h1 hRel1 ⊢
        omega
      have uB : S.Uses (q + a) b :=
        S.usesOfScale124 hb (c := T - (L + 2)) (by omega)
          (S.add (S.add (S.scaleMem hx.1 (by omega)) hd.1) (S.scaleMem hc.1 hWc0)) eqB
      exact nqaB uB
    · omega
  -- 5. Force u = 1, v = Wc, T = L + 2, k - μ = 1
  have hShort : ((k : Int) - μ - 1) * x = (u - 1) * d + (v - Wc) * c + (L + 2 - T) * b := by
    have h1 : q + a + x = q + x + a := by omega
    rw [hqaEq, hqxW] at h1
    simp only [T, Int.sub_mul, Int.add_mul, Int.one_mul] at h1 hRel1 ⊢
    omega
  have hSingleX : S.Single (((k : Int) - μ - 1) * x) x := by
    have mt : ((k : Int) - μ - 1).toNat < k + 1 := by omega
    have eq : mult x ((k : Int) - μ - 1).toNat = ((k : Int) - μ - 1) * x := by
      rw [multValue]; rw [show (((k : Int) - μ - 1).toNat : Int) = (k : Int) - μ - 1 by omega]
    rw [← eq]
    exact S.shortSingle P.critX mt
  have hu1 : u = 1 := by
    by_cases h : u = 1; exact h
    exfalso
    have ud : S.Uses (((k : Int) - μ - 1) * x) d :=
      S.usesOfScale124 hd (c := u - 1) (by omega)
        (S.add (S.scaleMem hc.1 (n := v - Wc) (by omega))
          (S.scaleMem hb.1 (n := L + 2 - T) (by omega))) (by omega)
    exact xd (hSingleX d hd ud).symm
  have hvW : v = Wc := by
    by_cases h : v = Wc; exact h
    exfalso
    have uc : S.Uses (((k : Int) - μ - 1) * x) c :=
      S.usesOfScale124 hc (c := v - Wc) (by omega)
        (S.add (S.scaleMem hd.1 (n := u - 1) (by omega))
          (S.scaleMem hb.1 (n := L + 2 - T) (by omega))) (by omega)
    exact xc (hSingleX c hc uc).symm
  have hTL : T = L + 2 := by
    by_cases h : T = L + 2; exact h
    exfalso
    have ub : S.Uses (((k : Int) - μ - 1) * x) b :=
      S.usesOfScale124 hb (c := L + 2 - T) (by omega)
        (S.add (S.scaleMem hd.1 (n := u - 1) (by omega))
          (S.scaleMem hc.1 (n := v - Wc) (by omega))) (by omega)
    exact xb (hSingleX b hb ub).symm
  have hkμ : (k : Int) - μ = 1 := by
    rw [hu1, hvW, hTL] at hShort
    simp at hShort
    have px := hx.2.1
    by_cases h : (k : Int) - μ - 1 = 0
    · omega
    · have : 1 ≤ (k : Int) - μ - 1 := by omega
      have := Int.mul_le_mul_of_nonneg_right this (by omega : (0 : Int) ≤ x)
      simp at this; omega
  have hqaDW : q + a = d + Wc * c := by rw [hqaEq, hu1, hvW, Int.one_mul]; omega
  have hRel1' : a + (L + 1) * b = x + d := by rw [hRel1, hkμ, Int.one_mul]
  have hCxTW' : mult x (k + 1) = (L + 2) * b + Wc * c := by rw [hCxTW, hTL]
  have hqxW' : q + x = (L + 1) * b + Wc * c := by
    rw [hqxW]; simp only [T] at hTL; rw [show T0 = L + 1 by omega]
  have hCd' : mult d (βd + 1) = ((k : Int) - 1) * x + L * b + c := by
    rw [show μ = (k : Int) - 1 by omega] at hCd; exact hCd
  have hpbEq : p + b + L * b = (R - 2) * a + d + M * c := by
    have h1 := hRel1'
    have h2 : mult x (k + 1) = p + a + x := by rw [nextMult]; omega
    simp only [Int.sub_mul, Int.add_mul, Int.one_mul] at h1 ⊢
    omega
  -- 6. (Wc + 1)*c = 2*a + (βd - 1)*d and Critical c (Wc + 1)
  have hWcCritEq : (Wc + 1) * c = 2 * a + ((βd : Int) - 1) * d := by
    refine extAlg124 (k := k) (βd := βd) hRel1' hCxTW' ?_ ?_
    · rw [multValue d (βd + 1), Int.natCast_add, Int.natCast_one] at hCd'; exact hCd'
    · rw [multValue x (k + 1), Int.natCast_add, Int.natCast_one, Int.sub_mul, Int.add_mul, Int.one_mul]
      omega
  obtain ⟨βc, hβc1, cc⟩ := S.critExistsNat124 hc ha ac
  have hWcLt : Wc < ((βc + 1 : Nat) : Int) := by
    by_cases hge : ((βc + 1 : Nat) : Int) ≤ Wc
    · exfalso
      obtain ⟨y, hy, yne, uy⟩ := S.critUsesOther124 hc cc
      have u1 : S.Uses (q + x) y :=
        S.critSubUses124 hc hge (S.scaleMem hb.1 (n := T0) (by omega)) (by omega) uy
      have u2 : S.Uses (q + a) y :=
        S.critSubUses124 hc hge hd.1 (by omega) uy
      rcases uqxOnly y hy u1 with hEq | hEq
      · rw [hEq] at u2
        rcases uqaOnly b hb u2 with h1 | h1
        · exact bc h1
        · exact bd h1
      · exact yne hEq
    · omega
  have hWcGe : ((βc + 1 : Nat) : Int) ≤ Wc + 1 := by
    have ua : S.Uses ((Wc + 1) * c) a :=
      S.usesOfScale124 ha (c := 2) (by omega) (S.scaleMem hd.1 (n := (βd : Int) - 1) (by omega)) hWcCritEq
    exact S.critGeOfUses124 hc ha ac cc (by omega) ua
  have hWcEq : Wc = (βc : Int) := by omega
  have hCcEq : mult c (βc + 1) = 2 * a + ((βd : Int) - 1) * d := by
    rw [multValue c (βc + 1), Int.natCast_add, Int.natCast_one, ← hWcEq]; exact hWcCritEq
  exact extTail124 P hL hβd cd cc hWc hCd' hRel1' hCx hCxRM hCxTW' hqxW' hpbEq
    hWcCritEq hWcEq hCcEq hR2 hM0 hRmax upxC upxOnly uqxOnly uqaOnly upcOnly hLpb

/-- **E88 paired_x_v3 + E120-P**: in a single-column paired-cell configuration,
    `x` cannot appear in the external residue `W_d`. -/
theorem noXInWd124 {l g : List Int} {p q x a b c d : Int} {k : Nat}
    (P : S.Paired124 l g p q x a b c d k) : ¬ S.Uses (Paired124.W x k a b d) x := by
  intro ux
  have ⟨hx, ha, hb, hc, hd⟩ := (⟨P.fr.ha, P.fr.hx, P.fr.hi, P.fr.hj, P.fr.hk⟩ :
    S.Atom x ∧ S.Atom a ∧ S.Atom b ∧ S.Atom c ∧ S.Atom d)
  have ⟨⟨xa, xb, xc, xd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cne⟩ := P.neAtoms
  have ⟨mx, ma, mb, mc, md⟩ := P.memG
  have ⟨epd, eqd, _⟩ := P.wRel d
  have ⟨wmd, wpd, nud⟩ := P.wProps hd (Ne.symm xd) (Ne.symm ad) (Ne.symm bd)
  -- p+d and q+d both use x
  have updX : S.Uses (p + d) x := by
    unfold Uses at ux ⊢; exact S.via (S.add hb.1 ux) (by omega)
  have uqdX : S.Uses (q + d) x := by
    unfold Uses at ux ⊢; exact S.via (S.add ha.1 ux) (by omega)
  -- Hence U(p+x) = {a, c} and U(q+x) = {b, c}
  have npxD : ¬ S.Uses (p + x) d := fun u => P.noBothUses (Ne.symm xd) u uqdX
  have nqxD : ¬ S.Uses (q + x) d := fun u => P.noBothUses xd updX u
  have npxB : ¬ S.Uses (p + x) b := fun u => P.noBothUses (Ne.symm xb) u (S.atSingle P.hq.1 hb P.eb.2.2)
  have nqxA : ¬ S.Uses (q + x) a := fun u => P.noBothUses xa (S.atSingle P.hp.1 ha P.ea.2.2) u
  have npxX : ¬ S.Uses (p + x) x := S.noLoop P.hp.1 x
  have nqxX : ¬ S.Uses (q + x) x := S.noLoop P.hq.1 x
  have ndP : [x, b, d, a, c].Nodup := by
    simp [xa, xb, xc, xd, ab, ac, ad, bc, bd, cne, Ne.symm xa, Ne.symm xb, Ne.symm xc, Ne.symm xd,
      Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cne]
  have ndQ : [x, a, d, b, c].Nodup := by
    simp [xa, xb, xc, xd, ab, ac, ad, bc, bd, cne, Ne.symm xa, Ne.symm xb, Ne.symm xc, Ne.symm xd,
      Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cne]
  obtain ⟨upxA, upxC, upxOnly⟩ :=
    P.twoSupportOfForbid ndP (P.covFrame (by intro z; simp; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp)))
      (P.occGeTwoP hx xa) npxX npxB npxD
  obtain ⟨uqxB, uqxC, uqxOnly⟩ :=
    P.twoSupportOfForbid ndQ (P.covFrame (by intro z; simp; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp)))
      (P.occGeTwoQ hx xb) nqxX nqxA nqxD
  -- W_d cannot use c, and cannot use both a and b
  have updB : S.Uses (p + d) b := S.usesOfAdd124 wmd (by omega)
  have uqdA : S.Uses (q + d) a := S.usesOfAdd124 wmd (by omega)
  have nwdC : ¬ S.Uses (Paired124.W x k a b d) c := by
    intro uc
    have h1 : S.Uses (p + d) c := by unfold Uses at uc ⊢; exact S.via (S.add hb.1 uc) (by omega)
    have h2 : S.Uses (q + d) c := by unfold Uses at uc ⊢; exact S.via (S.add ha.1 uc) (by omega)
    exact P.noTwoThreeRows.1 d md
      (S.occGeThree124 P.t.nd mx mb mc xb xc bc updX updB h1)
      (S.occGeThree124 P.t.nd mx ma mc xa xc ac uqdX uqdA h2)
  have nwdAB : ¬ (S.Uses (Paired124.W x k a b d) a ∧ S.Uses (Paired124.W x k a b d) b) := by
    rintro ⟨ua, ub⟩
    have h1 : S.Uses (p + d) a := by unfold Uses at ua ⊢; exact S.via (S.add hb.1 ua) (by omega)
    have h2 : S.Uses (q + d) b := by unfold Uses at ub ⊢; exact S.via (S.add ha.1 ub) (by omega)
    exact P.noTwoThreeRows.1 d md
      (S.occGeThree124 P.t.nd mx ma mb xa xb ab updX h1 updB)
      (S.occGeThree124 P.t.nd mx ma mb xa xb ab uqdX uqdA h2)
  -- Orient by swapPQ so that ¬Uses W_d a
  suffices hOriented : ∀ {p q a b : Int} (P' : S.Paired124 l g p q x a b c d k),
      S.Uses (Paired124.W x k a b d) x →
      ¬ S.Uses (Paired124.W x k a b d) a →
      ¬ S.Uses (Paired124.W x k a b d) c →
      S.Uses (p + x) a → S.Uses (p + x) c →
      (∀ z, S.Atom z → S.Uses (p + x) z → z = a ∨ z = c) →
      S.Uses (q + x) b → S.Uses (q + x) c →
      (∀ z, S.Atom z → S.Uses (q + x) z → z = b ∨ z = c) → False by
    by_cases hua : S.Uses (Paired124.W x k a b d) a
    · have nub : ¬ S.Uses (Paired124.W x k a b d) b := fun ub => nwdAB ⟨hua, ub⟩
      have wEq : Paired124.W x k b a d = Paired124.W x k a b d := by unfold Paired124.W; omega
      exact hOriented P.swapPQ (wEq ▸ ux) (wEq ▸ nub) (wEq ▸ nwdC)
        uqxB uqxC uqxOnly upxA upxC upxOnly
    · exact hOriented P ux hua nwdC upxA upxC upxOnly uqxB uqxC uqxOnly
  intro p' q' a' b' P' ux' na' nc' upxA' upxC' upxOnly' uqxB' uqxC' uqxOnly'
  have ⟨hx', ha', hb', hc', hd'⟩ := (⟨P'.fr.ha, P'.fr.hx, P'.fr.hi, P'.fr.hj, P'.fr.hk⟩ :
    S.Atom x ∧ S.Atom a' ∧ S.Atom b' ∧ S.Atom c ∧ S.Atom d)
  have ⟨⟨xa', xb', xc', xd'⟩, ⟨ab', ac', ad'⟩, ⟨bc', bd'⟩, cne'⟩ := P'.neAtoms
  have ⟨mx', ma', mb', mc', md'⟩ := P'.memG
  have ⟨wmd', wpd', nud'⟩ := P'.wProps hd' (Ne.symm xd') (Ne.symm ad') (Ne.symm bd')
  have ⟨wmc', wpc', nuc'⟩ := P'.wProps hc' (Ne.symm xc') (Ne.symm ac') (Ne.symm bc')
  have ⟨epc', eqc', _⟩ := P'.wRel c
  have ⟨epd', eqd', _⟩ := P'.wRel d
  -- W_d = μ*x + L*b with 1 ≤ μ < k, 0 ≤ L
  have onlyWd : ∀ z, S.Atom z → S.Uses (Paired124.W x k a' b' d) z → z = x ∨ z = b' := by
    intro z hz uz
    rcases P'.fr.gen z hz with rfl | rfl | rfl | rfl | rfl
    · exact .inr rfl
    · exact .inl rfl
    · exact absurd uz na'
    · exact absurd uz nc'
    · exact absurd uz nud'
  obtain ⟨μ, L, hμ, hL, hWd⟩ := usesWord (S := S) wmd' hx' onlyWd ux'
  have hμk : μ < (k : Int) := by
    by_cases hge : (k : Int) ≤ μ
    · exfalso
      have hdEq : d = a' + (b' + ((μ - (k : Int)) * x + L * b')) := by
        unfold Paired124.W at hWd; rw [multValue x k] at hWd; rw [Int.sub_mul]; omega
      have hpos2 : 0 < b' + ((μ - (k : Int)) * x + L * b') := by
        have h1 : 0 ≤ (μ - (k : Int)) * x := Int.mul_nonneg (by omega) (by have := hx'.2.1; omega)
        have h2 : 0 ≤ L * b' := Int.mul_nonneg hL (by have := hb'.2.1; omega)
        have := hb'.2.1; omega
      exact S.atomNoSum124 hd' ha'.1
        (S.add hb'.1 (S.add (S.scaleMem hx'.1 (by omega)) (S.scaleMem hb'.1 hL)))
        ha'.2.1 hpos2 hdEq
    · omega
  -- ¬Uses W_c x
  have nqcX : ¬ S.Uses (q' + c) x := fun u => P'.noBothUses (Ne.symm xc') upxC' u
  have npcX : ¬ S.Uses (p' + c) x := fun u => P'.noBothUses xc' u uqxC'
  have nwcX : ¬ S.Uses (Paired124.W x k a' b' c) x := fun u =>
    npcX (by unfold Uses at u ⊢; exact S.via (S.add hb'.1 u) (by omega))
  -- Case split on L > 0 vs L = 0
  by_cases hLp : 1 ≤ L
  · -- L > 0: q'+d uses {a', b', x} (3-support), so all other rows are 2-support
    have uqdA' : S.Uses (q' + d) a' := S.usesOfAdd124 wmd' (by omega)
    have uqdX' : S.Uses (q' + d) x :=
      S.usesOfScale124 hx' hμ (S.add ha'.1 (S.scaleMem hb'.1 hL)) (by omega)
    have uqdB' : S.Uses (q' + d) b' :=
      S.usesOfScale124 hb' hLp (S.add ha'.1 (S.scaleMem hx'.1 (n := μ) (by omega))) (by omega)
    have npbB : ¬ S.Uses (p' + b') b' := S.noLoop P'.hp.1 b'
    have npbX : ¬ S.Uses (p' + b') x := fun u => P'.noBothUses xb' u uqxB'
    have npbD : ¬ S.Uses (p' + b') d := fun u => P'.noBothUses (Ne.symm bd') u uqdB'
    have ndPb : [x, b', d, a', c].Nodup := by
      simp [xa', xb', xc', xd', ab', ac', ad', bc', bd', cne', Ne.symm xa', Ne.symm xb',
        Ne.symm xc', Ne.symm xd', Ne.symm ab', Ne.symm ac', Ne.symm ad', Ne.symm bc', Ne.symm bd',
        Ne.symm cne']
    obtain ⟨upbA, upbC, _⟩ :=
      P'.twoSupportOfForbid ndPb (P'.covFrame (by intro z; simp; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp)))
        (P'.occGeTwoP hb' (Ne.symm ab')) npbX npbB npbD
    have nqaA : ¬ S.Uses (q' + a') a' := S.noLoop P'.hq.1 a'
    have nqaX : ¬ S.Uses (q' + a') x := fun u => P'.noBothUses (Ne.symm xa') upxA' u
    have nqaB : ¬ S.Uses (q' + a') b' := fun u => P'.noBothUses ab' upbA u
    obtain ⟨uqaC, uqaD, uqaOnly⟩ :=
      P'.twoSupportOfForbid P'.fr.nd (P'.covFrame (fun _ => Iff.rfl))
        (P'.occGeTwoQ ha' ab') nqaX nqaA nqaB
    have npcA : ¬ S.Uses (p' + c) a' := fun u => P'.noBothUses ac' u uqaC
    have nqcB : ¬ S.Uses (q' + c) b' := fun u => P'.noBothUses (Ne.symm bc') upbC u
    have nwcA : ¬ S.Uses (Paired124.W x k a' b' c) a' := fun u =>
      npcA (by unfold Uses at u ⊢; exact S.via (S.add hb'.1 u) (by omega))
    have nwcB : ¬ S.Uses (Paired124.W x k a' b' c) b' := fun u =>
      nqcB (by unfold Uses at u ⊢; exact S.via (S.add ha'.1 u) (by omega))
    -- Single W_c d → W_c = D_d
    have sglWc : S.Single (Paired124.W x k a' b' c) d := by
      intro z hz uz
      rcases P'.fr.gen z hz with rfl | rfl | rfl | rfl | rfl
      · exact absurd uz nwcB
      · exact absurd uz nwcX
      · exact absurd uz nwcA
      · exact absurd uz nuc'
      · rfl
    obtain ⟨βd, hWcEq⟩ := S.onlyMult wmc' sglWc
    have hβd1 : 1 ≤ βd := by
      cases βd with
      | zero => rw [zeroMult] at hWcEq; omega
      | succ _ => omega
    obtain ⟨αd, cd0⟩ := S.criticalExists hd' hc' cne'
    have hαdLe : αd ≤ βd + 1 := by
      have eq1 : mult d (βd + 1) = μ * x + L * b' + c := by
        rw [nextMult, ← hWcEq]; unfold Paired124.W at hWd ⊢; omega
      have uc1 : S.Uses (mult d (βd + 1)) c :=
        S.usesOfAdd124 (S.add (S.scaleMem hx'.1 (by omega)) (S.scaleMem hb'.1 hL)) eq1
      have := S.critGeOfUses124 hd' hc' cne' cd0 (by omega : (0 : Int) ≤ ((βd + 1 : Nat) : Int))
        (by rwa [← multValue d (βd + 1)])
      omega
    have hαdGe : βd + 1 ≤ αd := by
      by_cases hlt : αd ≤ βd
      · exfalso
        obtain ⟨y, hy, yne, uy⟩ := S.critUsesOther124 hd' cd0
        have uy' : S.Uses (Paired124.W x k a' b' c) y := by
          rw [hWcEq]; unfold Uses at uy ⊢; exact S.via (S.add uy (S.diffMult hd'.1 hlt)) (by omega)
        exact yne (sglWc y hy uy')
      · omega
    have cd : S.Critical d (βd + 1) := (show αd = βd + 1 by omega) ▸ cd0
    have npcC : ¬ S.Uses (p' + c) c := S.noLoop P'.hp.1 c
    have ndPc : [x, a', c, b', d].Nodup := by
      simp [xa', xb', xc', xd', ab', ac', ad', bc', bd', cne', Ne.symm xa', Ne.symm xb',
        Ne.symm xc', Ne.symm xd', Ne.symm ab', Ne.symm ac', Ne.symm ad', Ne.symm bc', Ne.symm bd',
        Ne.symm cne']
    obtain ⟨upcB, upcD, upcOnly⟩ :=
      P'.twoSupportOfForbid ndPc (P'.covFrame (by intro z; simp; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp)))
        (P'.occGeTwoP hc' (Ne.symm ac')) npcX npcA npcC
    exact extClose124 P' hμ hL hμk hWd hβd1 cd hWcEq
      upxA' upxC' upxOnly' uqxB' uqxC' uqxOnly' uqaC uqaD uqaOnly upcB upcD upcOnly
      (fun _ => ⟨upbA, upbC⟩)
  · -- L = 0: W_d = μ*x, so a'+b' = (k-μ)*x + d; hence ¬Uses W_c a' and ¬Uses W_c b'
    have hL0 : L = 0 := by omega
    rw [hL0, Int.zero_mul, Int.add_zero] at hWd
    have habEq : a' + b' = ((k : Int) - μ) * x + d := by
      unfold Paired124.W at hWd; rw [multValue x k] at hWd; rw [Int.sub_mul]; omega
    have nwcA : ¬ S.Uses (Paired124.W x k a' b' c) a' := by
      intro ua
      have ux1 : S.Uses (p' + c) x := by
        unfold Uses at ua ⊢
        have h1 : S.mem (((k : Int) - μ - 1) * x + d) :=
          S.add (S.scaleMem hx'.1 (by omega)) hd'.1
        exact S.via (S.add h1 ua) (by
          rw [Int.sub_mul, Int.sub_mul, Int.one_mul]
          rw [Int.sub_mul] at habEq; omega)
      exact npcX ux1
    have nwcB : ¬ S.Uses (Paired124.W x k a' b' c) b' := by
      intro ub
      have ux1 : S.Uses (q' + c) x := by
        unfold Uses at ub ⊢
        have h1 : S.mem (((k : Int) - μ - 1) * x + d) :=
          S.add (S.scaleMem hx'.1 (by omega)) hd'.1
        exact S.via (S.add h1 ub) (by
          rw [Int.sub_mul, Int.sub_mul, Int.one_mul]
          rw [Int.sub_mul] at habEq; omega)
      exact nqcX ux1
    have sglWc : S.Single (Paired124.W x k a' b' c) d := by
      intro z hz uz
      rcases P'.fr.gen z hz with rfl | rfl | rfl | rfl | rfl
      · exact absurd uz nwcB
      · exact absurd uz nwcX
      · exact absurd uz nwcA
      · exact absurd uz nuc'
      · rfl
    obtain ⟨βd, hWcEq⟩ := S.onlyMult wmc' sglWc
    have hβd1 : 1 ≤ βd := by
      cases βd with
      | zero => rw [zeroMult] at hWcEq; omega
      | succ _ => omega
    obtain ⟨αd, cd0⟩ := S.criticalExists hd' hc' cne'
    have hαdLe : αd ≤ βd + 1 := by
      have eq1 : mult d (βd + 1) = μ * x + c := by
        rw [nextMult, ← hWcEq]; unfold Paired124.W at hWd ⊢; omega
      have uc1 : S.Uses (mult d (βd + 1)) c := S.usesOfAdd124 (S.scaleMem hx'.1 (by omega)) eq1
      have := S.critGeOfUses124 hd' hc' cne' cd0 (by omega : (0 : Int) ≤ ((βd + 1 : Nat) : Int))
        (by rwa [← multValue d (βd + 1)])
      omega
    have hαdGe : βd + 1 ≤ αd := by
      by_cases hlt : αd ≤ βd
      · exfalso
        obtain ⟨y, hy, yne, uy⟩ := S.critUsesOther124 hd' cd0
        have uy' : S.Uses (Paired124.W x k a' b' c) y := by
          rw [hWcEq]; unfold Uses at uy ⊢; exact S.via (S.add uy (S.diffMult hd'.1 hlt)) (by omega)
        exact yne (sglWc y hy uy')
      · omega
    have cd : S.Critical d (βd + 1) := (show αd = βd + 1 by omega) ▸ cd0
    -- Orient by swapPQ if necessary so ¬Uses (q'+a') b'
    suffices hL0Or : ∀ {p0 q0 a0 b0 : Int} (P0 : S.Paired124 l g p0 q0 x a0 b0 c d k),
        Paired124.W x k a0 b0 d = μ * x →
        Paired124.W x k a0 b0 c = mult d βd →
        S.Uses (p0 + x) a0 → S.Uses (p0 + x) c →
        (∀ z, S.Atom z → S.Uses (p0 + x) z → z = a0 ∨ z = c) →
        S.Uses (q0 + x) b0 → S.Uses (q0 + x) c →
        (∀ z, S.Atom z → S.Uses (q0 + x) z → z = b0 ∨ z = c) →
        ¬ S.Uses (q0 + a0) b0 → False by
      by_cases hqab : S.Uses (q' + a') b'
      · have npba : ¬ S.Uses (p' + b') a' := fun u => P'.noBothUses ab' u hqab
        have wde : Paired124.W x k b' a' d = μ * x := by unfold Paired124.W at hWd ⊢; omega
        have wce : Paired124.W x k b' a' c = mult d βd := by unfold Paired124.W at hWcEq ⊢; omega
        exact hL0Or P'.swapPQ wde wce uqxB' uqxC' uqxOnly' upxA' upxC' upxOnly' npba
      · exact hL0Or P' hWd hWcEq upxA' upxC' upxOnly' uqxB' uqxC' uqxOnly' hqab
    intro p0 q0 a0 b0 P0 hWd0 hWc0 upxA0 upxC0 upxOnly0 uqxB0 uqxC0 uqxOnly0 nqaB0
    have ⟨_, ha0, hb0, hc0, _⟩ := (⟨P0.fr.ha, P0.fr.hx, P0.fr.hi, P0.fr.hj, P0.fr.hk⟩ :
      S.Atom x ∧ S.Atom a0 ∧ S.Atom b0 ∧ S.Atom c ∧ S.Atom d)
    have ⟨⟨xa0, xb0, xc0, xd0⟩, ⟨ab0, ac0, ad0⟩, ⟨bc0, bd0⟩, cne0⟩ := P0.neAtoms
    have nqaA0 : ¬ S.Uses (q0 + a0) a0 := S.noLoop P0.hq.1 a0
    have nqaX0 : ¬ S.Uses (q0 + a0) x := fun u => P0.noBothUses (Ne.symm xa0) upxA0 u
    obtain ⟨uqaC0, uqaD0, uqaOnly0⟩ :=
      P0.twoSupportOfForbid P0.fr.nd (P0.covFrame (fun _ => Iff.rfl))
        (P0.occGeTwoQ ha0 ab0) nqaX0 nqaA0 nqaB0
    have npcA0 : ¬ S.Uses (p0 + c) a0 := fun u => P0.noBothUses ac0 u uqaC0
    have npcX0 : ¬ S.Uses (p0 + c) x := fun u => P0.noBothUses xc0 u uqxC0
    have npcC0 : ¬ S.Uses (p0 + c) c := S.noLoop P0.hp.1 c
    have ndPc0 : [x, a0, c, b0, d].Nodup := by
      simp [xa0, xb0, xc0, xd0, ab0, ac0, ad0, bc0, bd0, cne0, Ne.symm xa0, Ne.symm xb0,
        Ne.symm xc0, Ne.symm xd0, Ne.symm ab0, Ne.symm ac0, Ne.symm ad0, Ne.symm bc0, Ne.symm bd0,
        Ne.symm cne0]
    obtain ⟨upcB0, upcD0, upcOnly0⟩ :=
      P0.twoSupportOfForbid ndPc0 (P0.covFrame (by intro z; simp; constructor <;> (rintro (rfl|rfl|rfl|rfl|rfl) <;> simp)))
        (P0.occGeTwoP hc0 (Ne.symm ac0)) npcX0 npcA0 npcC0
    exact extClose124 P0 hμ (by omega : (0 : Int) ≤ 0) hμk (by rw [hWd0]; simp) hβd1 cd hWc0
      upxA0 upxC0 upxOnly0 uqxB0 uqxC0 uqxOnly0 uqaC0 uqaD0 uqaOnly0 upcB0 upcD0 upcOnly0
      (fun h => by omega)

theorem noXInWc124 {l g : List Int} {p q x a b c d : Int} {k : Nat}
    (P : S.Paired124 l g p q x a b c d k) : ¬ S.Uses (Paired124.W x k a b c) x :=
  noXInWd124 P.swapCD

end
end P20.NS
