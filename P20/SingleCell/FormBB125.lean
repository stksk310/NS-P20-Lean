module

public import P20.SingleCell.Schema125

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS)

/-!
# E125H FormBB125: Complete exclusion of dual `S14` (E120-BB)

Formalizes `E120/proofs/BB.md`: two distinct non-midpoint single-cell colours `{p1, q1}` and
`{p2, q2}`, both of Family B (in particular `S14`) with opposite generator ordering
`(a, x, i, j, k)` vs `(x, a, i, k, j)`, and `i ∈ U(q1 + x)`, `i ∈ U(q2 + a)`, cannot coexist
in a minimally 5-generated almost symmetric numerical semigroup of type ≥ 6 without crossings.

Note: the proof holds uniformly whether the third colour is a non-midpoint pair or a midpoint.
Built on `Schema125` (`E120-H`), using only standard Lean 4.19.0 axioms.
-/

/-- Data for two distinct non-midpoint single-cell colours in dual Family-B (`S14`) orientation:
    colour 1 uses `(a, x, i, j, k)` with `i ∈ U(q1 + x)`, and colour 2 uses `(x, a, i, k, j)`
    with `i ∈ U(q2 + a)`. -/
structure FormBBData125 (l g : List Int) (p1 q1 p2 q2 a x i j k : Int) (m1 m2 : Nat) : Type where
  F1 : FormBData125 S l g p1 q1 a x i j k m1
  F2 : FormBData125 S l g p2 q2 x a i k j m2
  hDiff : p2 ≠ p1 ∧ p2 ≠ q1
  hQx1I : S.Uses (q1 + x) i
  hQx2I : S.Uses (q2 + a) i

variable {S}

/-- Helper: in any `FormBData125` cell, every entry in column `k` has row atom `a` (`K_k ⊆ {a}`). -/
private theorem formBKkSub125 {l g : List Int} {p q a x i j k : Int} {m : Nat}
    (F : FormBData125 S l g p q a x i j k m)
    {βk : Nat} (ck : S.Critical k (βk + 1)) (hβkLe : (βk : Int) ≤ F.W)
    {r b : Int} (ek : S.Entry r b k) : b = a := by
  have C := F.C
  have hVaPos : 0 < F.V * a := by
    have := Int.mul_le_mul_of_nonneg_right F.hV1 (by have := C.fr.ha.2.1; omega : (0 : Int) ≤ a)
    have := C.fr.ha.2.1; omega
  have uqiB := S.mixedEntry125 C.fr.hk (v := q + i) ck hβkLe
    (S.scaleMem C.fr.ha.1 (n := F.V) (by have := F.hV1; omega)) hVaPos (by rw [F.hqi]; omega) ek
  rcases F.uqiOnly b ek.2.1 uqiB with h1 | h1
  · exact h1
  · exfalso; subst b; exact S.noLoop ek.1.1 k (S.atSingle ek.1.1 C.fr.hk ek.2.2)

/-- Oriented exclusion: under `FormBBData125`, column `k` cannot be occupied (`¬ S.FullAt k`). -/
private theorem bbOriented125 {l g : List Int} {p1 q1 p2 q2 a x i j k : Int} {m1 m2 : Nat}
    (B : FormBBData125 S l g p1 q1 p2 q2 a x i j k m1 m2) (hKk : S.FullAt k) : False := by
  have F1 := B.F1
  have F2 := B.F2
  have C1 := F1.C
  have C2 := F2.C
  have ⟨⟨ax, ai, aj, ak⟩, ⟨xi, xj, xk⟩, ⟨ij, ik⟩, jk⟩ := C1.neAtoms
  have ⟨ma, mx, mi, mj, mgk⟩ := C1.memG
  have ⟨hA1, hB1, hD1, hV1, hW1, hR1, hW21⟩ :=
    (⟨F1.hA1, F1.hB1, F1.hD1, F1.hV1, F1.hW1, F1.hR1, F2.hW1⟩ :
      1 ≤ F1.A ∧ 1 ≤ F1.B ∧ 1 ≤ F1.D ∧ 1 ≤ F1.V ∧ 1 ≤ F1.W ∧ 1 ≤ F1.R ∧ 1 ≤ F2.W)
  obtain ⟨nKi, hAeq, hHeq, hMeq, _, _, hLeq, hBE, hxk, hS2, _,
    h, hh0, hm1Eq, hW1Eq, hR1Eq, hC1Eq, hWk1⟩ := schemaB_H125 F1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h2, hh20, _, _, _, _, hWk2⟩ := schemaB_H125 F2
  -- Critical powers for k and j, and K_k ⊆ {a}, K_j ⊆ {x}
  obtain ⟨βk, _, ck⟩ := S.critExistsNat124 C1.fr.hk C1.fr.hi ik
  have hβkLe : (βk : Int) ≤ F1.W := by
    have uI : S.Uses ((F1.W + 1) * k) i :=
      S.usesOfAdd124 (S.add (S.scaleMem C1.fr.hx.1 (n := F1.S' - 1) (by omega))
        (S.scaleMem C1.fr.ha.1 hh0)) (by omega)
    have ge := S.critGeOfUses124 C1.fr.hk C1.fr.hi ik ck (by omega) uI
    omega
  obtain ⟨βj, _, cj⟩ := S.critExistsNat124 C1.fr.hj C1.fr.hi ij
  have hβjLe : (βj : Int) ≤ F2.W := by
    have uI : S.Uses ((F2.W + 1) * j) i :=
      S.usesOfAdd124 (S.add (S.scaleMem C1.fr.ha.1 (n := F2.S' - 1) (by have := F2.hS1; omega))
        (S.scaleMem C1.fr.hx.1 hh20)) (by omega)
    have ge := S.critGeOfUses124 C1.fr.hj C1.fr.hi ij cj (by omega) uI
    omega
  have hKkSub : ∀ u b, S.Entry u b k → b = a := fun u b e => formBKkSub125 F1 ck hβkLe e
  have hKjSub : ∀ u b, S.Entry u b j → b = x := fun u b e => formBKkSub125 F2 cj hβjLe e
  -- Pick an entry in column k: Entry r a k
  obtain ⟨r, b, ek⟩ := hKk
  have hba : b = a := hKkSub r b ek
  subst b
  obtain ⟨hr, _, n, ck', er⟩ := (S.entryIff C1.fr.hk).mp ek
  have hn : n = βk := Nat.succ.inj (S.criticalUnique ck' ck)
  subst n
  let s := S.F - r
  have hs : S.P s := S.reflect C1.t.asym hr
  -- 1. β_k = F1.W (else U(C_k) = {a, k} ⇒ C_k is a pure a-power ⇒ contradicts x ∈ U(C_a))
  have hβkEq : (βk : Int) = F1.W := by
    by_cases hlt : (βk : Int) < F1.W
    · exfalso
      have onlyAK : ∀ z, S.Atom z → S.Uses (mult k (βk + 1)) z → z = a ∨ z = k := fun z hz uz =>
        F1.uqiOnly z hz (S.critSubUses124 C1.fr.hk (v := q1 + i)
          (by omega : ((βk + 1 : Nat) : Int) ≤ F1.W)
          (S.scaleMem C1.fr.ha.1 (n := F1.V) (by omega)) (by rw [F1.hqi]; omega) uz)
      obtain ⟨y, hy, yne, uy⟩ := S.critUsesOther124 C1.fr.hk ck
      have hya : y = a := by rcases onlyAK y hy uy with h1 | h1; exact h1; exact absurd h1 yne
      subst y
      -- Factor (mult k (βk + 1) - a) ∈ S using Frame a x i j k
      obtain ⟨ca, cx, ci, cj', ck0, eq⟩ := S.factor5 C1.fr uy
      have hcx0 : cx = 0 := by
        by_cases h0 : cx = 0; exact h0
        exfalso
        have ux : S.Uses (mult k (βk + 1)) x :=
          S.via (S.add ((S.wordUses C1.fr eq).2.1 (by omega)) C1.fr.ha.1) (by omega)
        rcases onlyAK x C1.fr.hx ux with h1 | h1 <;> omega
      have hci0 : ci = 0 := by
        by_cases h0 : ci = 0; exact h0
        exfalso
        have ui : S.Uses (mult k (βk + 1)) i :=
          S.via (S.add ((S.wordUses C1.fr eq).2.2.1 (by omega)) C1.fr.ha.1) (by omega)
        rcases onlyAK i C1.fr.hi ui with h1 | h1 <;> omega
      have hcj0 : cj' = 0 := by
        by_cases h0 : cj' = 0; exact h0
        exfalso
        have uj : S.Uses (mult k (βk + 1)) j :=
          S.via (S.add ((S.wordUses C1.fr eq).2.2.2.1 (by omega)) C1.fr.ha.1) (by omega)
        rcases onlyAK j C1.fr.hj uj with h1 | h1 <;> omega
      subst hcx0; subst hci0; subst hcj0
      simp only [word5, multValue, Int.natCast_zero, Int.zero_mul, Int.zero_add, Int.add_zero] at eq
      have hCkPow : ((βk + 1 : Nat) : Int) * k = ((ca + 1 : Nat) : Int) * a + (ck0 : Int) * k := by
        simp only [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul] at eq ⊢; omega
      have hck0Zero : ck0 = 0 := by
        by_cases h0 : ck0 = 0; exact h0
        exfalso
        by_cases hge : βk + 1 ≤ ck0
        · have p1 := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ ((ca + 1 : Nat) : Int))
            (by have := C1.fr.ha.2.1; omega : (0 : Int) ≤ a)
          have p2 := Int.mul_nonneg (by omega : (0 : Int) ≤ (ck0 : Int) - ((βk + 1 : Nat) : Int))
            (by have := C1.fr.hk.2.1; omega : (0 : Int) ≤ k)
          have := C1.fr.ha.2.1; rw [Int.sub_mul] at p2; omega
        · have hlt2 : βk + 1 - ck0 < βk + 1 := by omega
          have hSgl : S.Single (mult k (βk + 1 - ck0)) k := S.shortSingle ck hlt2
          have uA : S.Uses (mult k (βk + 1 - ck0)) a :=
            S.usesOfScale124 C1.fr.ha (c := ((ca + 1 : Nat) : Int)) (by omega) S.zero (by
              rw [multValue, show ((βk + 1 - ck0 : Nat) : Int) = ((βk + 1 : Nat) : Int) - (ck0 : Int) by omega,
                Int.sub_mul]; omega)
          exact ak (hSgl a C1.fr.ha uA)
      subst hck0Zero
      rw [Int.natCast_zero, Int.zero_mul, Int.add_zero] at hCkPow
      -- Compare ca + 1 with m2 + 1 (since C_a = mult a (m2 + 1) uses x!)
      by_cases hltA : ca + 1 < m2 + 1
      · have hSglA : S.Single (mult a (ca + 1)) a := S.shortSingle C2.critX hltA
        have uK : S.Uses (mult a (ca + 1)) k :=
          S.usesOfScale124 C1.fr.hk (c := ((βk + 1 : Nat) : Int)) (by omega) S.zero (by
            rw [multValue]; omega)
        exact ak (hSglA k C1.fr.hk uK).symm
      · have uCaX : S.Uses (mult a (m2 + 1)) x := by
          have hCa : mult a (m2 + 1) = (p2 + a) + x := by rw [nextMult, ← C2.hA]; omega
          exact S.usesOfAdd124 (C2.hp.1.2 a C1.fr.ha.1 C1.fr.ha.2.1) hCa
        have uCkX : S.Uses (mult k (βk + 1)) x :=
          S.critSubUses124 C1.fr.ha (m := ((ca + 1 : Nat) : Int)) (by omega) S.zero (by
            rw [multValue, hCkPow]; omega) uCaX
        rcases onlyAK x C1.fr.hx uCkX with h1 | h1 <;> omega
    · omega
  -- 2. h ≥ 2 (h = 0 ⇒ p1+i contains W*k + j ⇒ uses a; h = 1 ⇒ s = (q1+x-i)+j ∈ S)
  have hh2 : 2 ≤ h := by
    by_cases h0 : h = 0
    · exfalso
      have hpi' : p1 + i = F1.W * k + j := by
        have hp1i := F1.hpi; rw [hC1Eq, h0, Int.add_zero, Int.one_mul] at hp1i
        rw [hW1Eq, h0, Int.add_zero]; omega
      have uA := S.mixedEntry125 C1.fr.hk ck (by omega : (βk : Int) ≤ F1.W)
        C1.fr.hj.1 C1.fr.hj.2.1 hpi' ek
      rcases F1.upiOnly a C1.fr.ha uA with h1 | h1 <;> omega
    · by_cases h1 : h = 1
      · exfalso
        have hrEq : r = p1 + i - x - j := by
          have hpi' := F1.hpi; rw [hC1Eq, h1] at hpi'
          have hW' : F1.W = F1.D + 1 := by omega
          rw [multValue, hβkEq, hW'] at er
          simp only [Int.add_mul, Int.one_mul] at hpi' er ⊢; omega
        have hsEq : s = (q1 + x - i) + j := by
          have := C1.pq; simp only [s]; omega
        exact hs.1.1 (S.via (S.add B.hQx1I C1.fr.hj.1) hsEq.symm)
      · omega
  -- 3. Explicit formulas for r + k, r + x, s + x, s + j
  have her : r + a = F1.W * k := by rw [er, multValue, hβkEq]
  have hrk : r + k = (F1.S' - 1) * x + i + (h - 1) * a := by
    simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at hWk1 ⊢; omega
  have hrx : r + x = (F1.W - 1) * k + j := by
    simp only [Int.sub_mul, Int.one_mul]; omega
  have hsx : s + x = (F1.V + 2) * a + (F1.B - 1) * i := by
    have hpx := F1.hpx; rw [hAeq, Int.one_mul] at hpx
    have hqi := F1.hqi; have hpq := C1.pq
    simp only [s, Int.add_mul, Int.sub_mul, Int.one_mul] at hpx hqi ⊢; omega
  have hsj : s + j = (F1.V + 1) * a + (F1.B - 1) * i + k := by
    simp only [Int.add_mul, Int.one_mul] at hsx ⊢; omega
  -- 4. B ≥ 2 (if B = 1 then s + x = (V + 2) * a violates C_a / single-cell p2)
  have hB2 : 2 ≤ F1.B := by
    by_cases hB1' : F1.B = 1
    · exfalso
      rw [hB1', Int.sub_self, Int.zero_mul, Int.add_zero] at hsx
      by_cases hlt : F1.V + 2 < (m2 : Int)
      · have hSgl : S.Single (s + x) a := by
          have eq : mult a (F1.V + 2).toNat = s + x := by
            rw [multValue, show ((F1.V + 2).toNat : Int) = F1.V + 2 by omega]; exact hsx.symm
          rw [← eq]; exact S.shortSingle C2.critX (by omega)
        have esa : S.Entry s x a := ⟨hs, C1.fr.hx, hSgl⟩
        obtain ⟨_, _, n2, ca', eq2⟩ := (S.entryIff C1.fr.ha).mp esa
        have hn2 : n2 = m2 := Nat.succ.inj (S.criticalUnique ca' C2.critX)
        subst n2
        rw [multValue] at eq2
        have hpos : 0 < ((m2 : Int) - (F1.V + 2)) * a := by
          have := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ (m2 : Int) - (F1.V + 2))
            (by have := C1.fr.ha.2.1; omega : (0 : Int) ≤ a)
          have := C1.fr.ha.2.1; omega
        rw [Int.sub_mul] at hpos; omega
      · by_cases heq : F1.V + 2 = (m2 : Int)
        · have hsp2 : s = p2 := by
            have h2 := C2.hA; rw [multValue] at h2; rw [heq] at hsx; omega
          have hrq2 : r = q2 := by
            have := C2.pq; simp only [s] at hsp2; omega
          rw [hrq2] at ek
          exact C2.onlyQ a k ek
        · have uCaX : S.Uses (mult a (m2 + 1)) x := by
            have hCa : mult a (m2 + 1) = (p2 + a) + x := by rw [nextMult, ← C2.hA]; omega
            exact S.usesOfAdd124 (C2.hp.1.2 a C1.fr.ha.1 C1.fr.ha.2.1) hCa
          have usxX : S.Uses (s + x) x :=
            S.critSubUses124 C1.fr.ha (m := F1.V + 2) (by omega) S.zero (by omega) uCaX
          exact S.noLoop hs.1 x usxX
    · omega
  -- 5. Distinct 3-support rows r + k (uses x, i, a) and s + j (uses a, i, k) ⇒ ≥ 2 exclusive columns!
  have urkX : S.Uses (r + k) x :=
    S.usesOfScale124 C1.fr.hx (c := F1.S' - 1) (by omega)
      (S.add C1.fr.hi.1 (S.scaleMem C1.fr.ha.1 (n := h - 1) (by omega))) (by omega)
  have urkI : S.Uses (r + k) i :=
    S.usesOfAdd124 (S.add (S.scaleMem C1.fr.hx.1 (n := F1.S' - 1) (by omega))
      (S.scaleMem C1.fr.ha.1 (n := h - 1) (by omega))) (by omega)
  have urkA : S.Uses (r + k) a :=
    S.usesOfScale124 C1.fr.ha (c := h - 1) (by omega)
      (S.add (S.scaleMem C1.fr.hx.1 (n := F1.S' - 1) (by omega)) C1.fr.hi.1) (by omega)
  have occRk : 3 ≤ S.occ g (r + k) :=
    S.occGeThree124 C1.t.nd mx mi ma xi (Ne.symm ax) (Ne.symm ai) urkX urkI urkA
  have usjA : S.Uses (s + j) a :=
    S.usesOfScale124 C1.fr.ha (c := F1.V + 1) (by omega)
      (S.add (S.scaleMem C1.fr.hi.1 (n := F1.B - 1) (by omega)) C1.fr.hk.1) (by omega)
  have usjI : S.Uses (s + j) i :=
    S.usesOfScale124 C1.fr.hi (c := F1.B - 1) (by omega)
      (S.add (S.scaleMem C1.fr.ha.1 (n := F1.V + 1) (by omega)) C1.fr.hk.1) (by omega)
  have usjK : S.Uses (s + j) k :=
    S.usesOfAdd124 (S.add (S.scaleMem C1.fr.ha.1 (n := F1.V + 1) (by omega))
      (S.scaleMem C1.fr.hi.1 (n := F1.B - 1) (by omega))) (by omega)
  have occSj : 3 ≤ S.occ g (s + j) :=
    S.occGeThree124 C1.t.nd ma mi mgk ai ak ik usjA usjI usjK
  have h2r : 2 ≤ num g (S.exclusive113 r) :=
    S.exGeTwoOfTwoThreeSameColour125 C1.t C1.nc hr (.inr rfl) mgk mj (Ne.symm jk) occRk occSj
  -- r ≠ p1, q1, p2, q2 (since r appears in k while C1 only in x and C2 only in a)
  have hDiff1 : r ≠ p1 ∧ r ≠ q1 := by
    constructor <;> intro hEq
    · rw [hEq] at ek; exact xk.symm (C1.onlyCol k C1.fr.hk (.inl ⟨a, ek⟩))
    · rw [hEq] at ek; exact xk.symm (C1.onlyCol k C1.fr.hk (.inr ⟨a, ek⟩))
  have hDiff2 : r ≠ p2 ∧ r ≠ q2 := by
    constructor <;> intro hEq
    · rw [hEq] at ek; exact ak.symm (C2.onlyCol k C1.fr.hk (.inl ⟨a, ek⟩))
    · rw [hEq] at ek; exact ak.symm (C2.onlyCol k C1.fr.hk (.inr ⟨a, ek⟩))
  -- Since i is empty, x belongs to p1, and a belongs to p2, r's 2 exclusive columns MUST include j!
  have exRJ : S.exclusive113 r j := by
    by_cases hJ : S.exclusive113 r j; exact hJ
    exfalso
    have hOnlyK : ∀ z, z ∈ g → S.exclusive113 r z → z = k := by
      intro z mz ez
      have hz := (C1.t.atoms z).mp mz
      rcases C1.fr.gen z hz with rfl | rfl | rfl | rfl | rfl
      · obtain ⟨u0, b0, _, e0⟩ := ez.2.1; exact absurd ⟨u0, b0, e0⟩ nKi
      · rcases S.exclusiveDisjoint124 C2.exX ez with h1 | h1
        · exact absurd h1 hDiff2.1
        · exact absurd (by have := C2.pq; omega) hDiff2.2
      · rcases S.exclusiveDisjoint124 C1.exX ez with h1 | h1
        · exact absurd h1 hDiff1.1
        · exact absurd (by have := C1.pq; omega) hDiff1.2
      · exact absurd ez hJ
      · rfl
    have hle : num g (S.exclusive113 r) ≤ 1 :=
      numOne C1.t.nd (fun z1 m1 z2 m2 e1 e2 => by rw [hOnlyK z1 m1 e1, hOnlyK z2 m2 e2])
    omega
  -- Hence r or s has an entry in column j, necessarily in row x (K_j ⊆ {x}), impossible since r+x, s+x are mixed!
  obtain ⟨u, b', hu, ej⟩ := exRJ.2.1
  have hbx : b' = x := hKjSub u b' ej
  subst b'
  rcases hu with huR | huS
  · -- r + x = (W - 1)*k + j uses k ≠ j
    rw [huR] at ej
    have urxK : S.Uses (r + x) k :=
      S.usesOfScale124 C1.fr.hk (c := F1.W - 1) (by omega) C1.fr.hj.1 (by omega)
    exact jk (ej.2.2 k C1.fr.hk urxK).symm
  · -- s + x = (V + 2)*a + (B - 1)*i uses a ≠ j
    have hEqS : u = s := by simp only [s]; omega
    rw [hEqS] at ej
    have usxA : S.Uses (s + x) a :=
      S.usesOfScale124 C1.fr.ha (c := F1.V + 2) (by omega)
        (S.scaleMem C1.fr.hi.1 (n := F1.B - 1) (by omega)) (by omega)
    exact aj (ej.2.2 a C1.fr.ha usxA)

/-- **E120-BB (Main theorem)**: two distinct non-midpoint single-cell colours in dual Family-B
    (`S14`) orientation `(a, x, i, j, k)` vs `(x, a, i, k, j)` cannot coexist. -/
theorem noFormBB125 {l g : List Int} {p1 q1 p2 q2 a x i j k : Int} {m1 m2 : Nat}
    (B : FormBBData125 S l g p1 q1 p2 q2 a x i j k m1 m2) : False := by
  have C1 := B.F1.C
  have C2 := B.F2.C
  obtain ⟨nKi, _⟩ := schemaB_H125 B.F1
  -- A third colour exists and owns an exclusive column y ∈ g \ {i, x, a} = {j, k}
  obtain ⟨r3, hr3, nr3p1, nr3q1, nr3p2, nr3q2⟩ :=
    S.thirdColour124 (r1 := p1) (r2 := p2) C1.t
  have ho3 := S.exclusiveOwned124 C1.t C1.nc hr3
  obtain ⟨y, my, ex3⟩ := (numPos C1.t.nd).mp ho3
  have hy := (C1.t.atoms y).mp my
  obtain ⟨u3, b3, _, e3⟩ := ex3.2.1
  rcases C1.fr.gen y hy with rfl | rfl | rfl | rfl | rfl
  · exact nKi ⟨u3, b3, e3⟩
  · rcases S.exclusiveDisjoint124 C2.exX ex3 with h1 | h1
    · exact nr3p2 h1
    · exact nr3q2 h1
  · rcases S.exclusiveDisjoint124 C1.exX ex3 with h1 | h1
    · exact nr3p1 h1
    · exact nr3q1 h1
  · -- y = j is occupied: apply bbOriented125 to the swapped dual pair (F2, F1)!
    have hDiffSwap : p1 ≠ p2 ∧ p1 ≠ q2 :=
      ⟨Ne.symm B.hDiff.1, fun h => B.hDiff.2 (by have := C1.pq; have := C2.pq; omega)⟩
    exact bbOriented125 ⟨B.F2, B.F1, hDiffSwap, B.hQx2I, B.hQx1I⟩ ⟨u3, b3, e3⟩
  · -- y = k is occupied: apply bbOriented125 directly to (F1, F2)!
    exact bbOriented125 B ⟨u3, b3, e3⟩

end
end P20.NS
