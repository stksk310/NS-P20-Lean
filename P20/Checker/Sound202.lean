module

public import P20.Assembly.Final201
public import P20.Checker.Chk202

@[expose] public section

/-!
# E202N Sound202: Semigroup Bridge for `Chk202` (`E99-L`, `E102-C`, `E102-L`, `E93-D`)

Proves that any genuine minimally 5-generated almost symmetric numerical semigroup `S : NS`
with `S.Frame a x i j k` satisfies all algebraic hypotheses of `P20.Chk202.Model`:
- Cone closure (`cone_sound202`),
- Cancellation law `E102-C` (`cancelC_sound202`),
- Critical predecessor `β z ≥ 1` with `S.Critical (atom z) (β z + 1)`,
- All `E99-L` / `E102-L` coefficient lower/upper bounds, pure-word criticality,
  2-support split `K_z = {w}`, transfer bounds, and `E93-D` 3-support critical filter.
-/

namespace P20.NS
noncomputable section
open Classical
open P20.Chk202

variable {S : NS} {a x i j k : Int}

/-- Indexed access to the 5 atoms `(a, x, i, j, k)` of a frame. -/
def atomOf (a x i j k : Int) : Nat → Int
  | 0 => a
  | 1 => x
  | 2 => i
  | 3 => j
  | _ => k

theorem atomOf_atom (fr : S.Frame a x i j k) : ∀ z, z < 5 → S.Atom (atomOf a x i j k z) := by
  intro z hz
  have : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact fr.ha
  · exact fr.hx
  · exact fr.hi
  · exact fr.hj
  · exact fr.hk

theorem atomOf_inj (fr : S.Frame a x i j k) {z1 z2 : Nat} (h1 : z1 < 5) (h2 : z2 < 5)
    (heq : atomOf a x i j k z1 = atomOf a x i j k z2) : z1 = z2 := by
  have nd := fr.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  have h1' : z1 = 0 ∨ z1 = 1 ∨ z1 = 2 ∨ z1 = 3 ∨ z1 = 4 := by omega
  have h2' : z2 = 0 ∨ z2 = 1 ∨ z2 = 2 ∨ z2 = 3 ∨ z2 = 4 := by omega
  rcases h1' with rfl | rfl | rfl | rfl | rfl <;>
    rcases h2' with rfl | rfl | rfl | rfl | rfl <;>
    simp only [atomOf] at heq <;> first | rfl | exact absurd heq (by simp_all) | exact absurd heq.symm (by simp_all)

theorem atomOf_surj (fr : S.Frame a x i j k) {h : Int} (hh : S.Atom h) :
    ∃ z, z < 5 ∧ atomOf a x i j k z = h := by
  rcases fr.gen h hh with rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, by omega, rfl⟩
  · exact ⟨0, by omega, rfl⟩
  · exact ⟨1, by omega, rfl⟩
  · exact ⟨3, by omega, rfl⟩
  · exact ⟨4, by omega, rfl⟩

/-- Nonnegative linear combination of the five atoms lies in `S`. -/
theorem cone_sound202 (fr : S.Frame a x i j k) (c : Nat → Int) (hnn : ∀ z, z < 5 → 0 ≤ c z) :
    S.mem (c 0 * a + c 1 * x + c 2 * i + c 3 * j + c 4 * k) := by
  have hm : ∀ z, z < 5 → S.mem (c z * atomOf a x i j k z) := by
    intro z hz
    have hcz := hnn z hz
    have ha := atomOf_atom fr z hz
    have heq : c z * atomOf a x i j k z = mult (atomOf a x i j k z) (c z).toNat := by
      rw [multValue, show ((c z).toNat : Int) = c z by omega]
    rw [heq]
    exact S.mult_mem ha.1 _
  have h0 := hm 0 (by omega)
  have h1 := hm 1 (by omega)
  have h2 := hm 2 (by omega)
  have h3 := hm 3 (by omega)
  have h4 := hm 4 (by omega)
  simp only [atomOf] at h0 h1 h2 h3 h4
  exact S.add (S.add (S.add (S.add h0 h1) h2) h3) h4

/-- Convert a list factorization `S.Z v w` into its 5-coordinate multiplicity vector. -/
theorem word_to_vec202 (fr : S.Frame a x i j k) {v : Int} {w : List Int} (hw : S.Z v w) :
    let c := fun z => (w.count (atomOf a x i j k z) : Int)
    (∀ z, z < 5 → 0 ≤ c z) ∧
    v = c 0 * a + c 1 * x + c 2 * i + c 3 * j + c 4 * k ∧
    (∀ z, z < 5 → (0 < c z ↔ atomOf a x i j k z ∈ w)) := by
  dsimp only
  refine ⟨fun _ _ => by omega, ?_, fun z _ => ?_⟩
  · have hsum : ∀ l : List Int, (∀ b ∈ l, S.Atom b) →
        l.sum = (l.count a : Int) * a + (l.count x : Int) * x + (l.count i : Int) * i +
                (l.count j : Int) * j + (l.count k : Int) * k := by
      intro l hl
      induction l with
      | nil => simp
      | cons b bs ih =>
        have hb := hl b (by simp)
        have ih' := ih (fun u hu => hl u (by simp [hu]))
        simp only [List.sum_cons, List.count_cons]
        obtain ⟨z, hz, hzeq⟩ := atomOf_surj fr hb
        have hne : ∀ z', z' < 5 → z' ≠ z → (b == atomOf a x i j k z') = false := by
          intro z' hz' hne'
          apply beq_false_of_ne
          intro e; exact hne' (atomOf_inj fr hz' hz (e.symm.trans hzeq.symm))
        have h01 : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
        rcases h01 with rfl | rfl | rfl | rfl | rfl
        · simp only [atomOf] at hzeq
          have e1 := hne 1 (by omega) (by omega)
          have e2 := hne 2 (by omega) (by omega)
          have e3 := hne 3 (by omega) (by omega)
          have e4 := hne 4 (by omega) (by omega)
          simp only [atomOf] at e1 e2 e3 e4
          rw [hzeq] at ih' ⊢
          rw [beq_self_eq_true, e1, e2, e3, e4]
          simp [Int.add_mul]; omega
        · simp only [atomOf] at hzeq
          have e0 := hne 0 (by omega) (by omega)
          have e2 := hne 2 (by omega) (by omega)
          have e3 := hne 3 (by omega) (by omega)
          have e4 := hne 4 (by omega) (by omega)
          simp only [atomOf] at e0 e2 e3 e4
          rw [hzeq] at ih' ⊢
          rw [e0, beq_self_eq_true, e2, e3, e4]
          simp [Int.add_mul]; omega
        · simp only [atomOf] at hzeq
          have e0 := hne 0 (by omega) (by omega)
          have e1 := hne 1 (by omega) (by omega)
          have e3 := hne 3 (by omega) (by omega)
          have e4 := hne 4 (by omega) (by omega)
          simp only [atomOf] at e0 e1 e3 e4
          rw [hzeq] at ih' ⊢
          rw [e0, e1, beq_self_eq_true, e3, e4]
          simp [Int.add_mul]; omega
        · simp only [atomOf] at hzeq
          have e0 := hne 0 (by omega) (by omega)
          have e1 := hne 1 (by omega) (by omega)
          have e2 := hne 2 (by omega) (by omega)
          have e4 := hne 4 (by omega) (by omega)
          simp only [atomOf] at e0 e1 e2 e4
          rw [hzeq] at ih' ⊢
          rw [e0, e1, e2, beq_self_eq_true, e4]
          simp [Int.add_mul]; omega
        · simp only [atomOf] at hzeq
          have e0 := hne 0 (by omega) (by omega)
          have e1 := hne 1 (by omega) (by omega)
          have e2 := hne 2 (by omega) (by omega)
          have e3 := hne 3 (by omega) (by omega)
          simp only [atomOf] at e0 e1 e2 e3
          rw [hzeq] at ih' ⊢
          rw [e0, e1, e2, e3, beq_self_eq_true]
          simp [Int.add_mul]; omega
    rw [← hw.2]
    exact hsum w hw.1
  · constructor
    · intro hp; exact List.count_pos_iff.mp (by omega)
    · intro hm; have := List.count_pos_iff.mpr hm; omega

/-- Every atom `z` in a 5-atom frame has a unique critical multiple `n ≥ 2` (`S.Critical z n`). -/
theorem critical_ge_two202 (fr : S.Frame a x i j k) {z : Nat} (hz : z < 5) :
    ∃ β : Nat, 1 ≤ β ∧ S.Critical (atomOf a x i j k z) (β + 1) := by
  have haz := atomOf_atom fr z hz
  let yIdx := if z = 0 then 1 else 0
  have hyLt : yIdx < 5 := by simp [yIdx]; split <;> omega
  have hay := atomOf_atom fr yIdx hyLt
  have hne : atomOf a x i j k yIdx ≠ atomOf a x i j k z := by
    intro e
    have := atomOf_inj fr hyLt hz e
    simp only [yIdx] at this
    split at this <;> omega
  obtain ⟨n, hcrit⟩ := S.criticalExists haz hay hne
  have hpos : 0 < n := hcrit.1.1
  have hne1 : n ≠ 1 := by
    intro hn1
    subst hn1
    obtain ⟨_, w, ⟨hwA, hwSum⟩, hnz⟩ := hcrit.1
    change w.sum = 0 + atomOf a x i j k z at hwSum
    cases w with
    | nil => have := haz.2.1; simp at hwSum; omega
    | cons b bs =>
      have hb := hwA b (by simp)
      cases bs with
      | nil =>
        simp at hwSum
        exact hnz (by simp [hwSum])
      | cons c cs =>
        have hc := hwA c (by simp)
        have hcs : S.mem (c :: cs).sum := S.sumMem (c :: cs) (fun u hu => hwA u (by simp [hu]))
        have hpos1 : 0 < b := hb.2.1
        have hpos2 : 0 < (c :: cs).sum := by
          have := hc.2.1
          have := S.pos (S.sumMem cs (fun u hu => hwA u (by simp [hu])))
          simp [List.sum_cons]; omega
        have hsumEq : atomOf a x i j k z = b + (c :: cs).sum := by
          rw [List.sum_cons] at hwSum; omega
        rcases haz.2.2 b (c :: cs).sum hb.1 hcs hsumEq with h0 | h0 <;> omega
  refine ⟨n - 1, by omega, ?_⟩
  rw [show n - 1 + 1 = n by omega]
  exact hcrit

/-- Canonical critical predecessor `β z ≥ 1` for atom `z` of frame `fr`. -/
def betaOf (fr : S.Frame a x i j k) (z : Nat) : Nat :=
  if hz : z < 5 then Classical.choose (critical_ge_two202 fr hz) else 1

theorem betaOf_pos (fr : S.Frame a x i j k) (z : Nat) (hz : z < 5) :
    1 ≤ (betaOf fr z : Int) := by
  unfold betaOf
  simp only [hz, ↓reduceDIte]
  have := (Classical.choose_spec (critical_ge_two202 fr hz)).1
  omega

theorem betaOf_crit (fr : S.Frame a x i j k) (z : Nat) (hz : z < 5) :
    S.Critical (atomOf a x i j k z) (betaOf fr z + 1) := by
  unfold betaOf
  simp only [hz, ↓reduceDIte]
  exact (Classical.choose_spec (critical_ge_two202 fr hz)).2

/-- Build an explicit factorization list from nonnegative integer coefficients on 5 atoms. -/
private theorem build_word202 (fr : S.Frame a x i j k) (c : Nat → Nat) :
    ∃ w : List Int, S.Z ((c 0 : Int) * a + (c 1 : Int) * x + (c 2 : Int) * i +
                         (c 3 : Int) * j + (c 4 : Int) * k) w ∧
      (∀ z, z < 5 → c z = 0 → atomOf a x i j k z ∉ w) := by
  let w := List.replicate (c 0) a ++ List.replicate (c 1) x ++ List.replicate (c 2) i ++
           List.replicate (c 3) j ++ List.replicate (c 4) k
  have rep_sum : ∀ (v : Int) (n : Nat), (List.replicate n v).sum = (n : Int) * v := by
    intro v n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.sum_cons, ih]
      simp [Int.add_mul]; omega
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  · intro u hu
    simp only [w, List.mem_append, List.mem_replicate] at hu
    rcases hu with ((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩)
    · exact fr.ha
    · exact fr.hx
    · exact fr.hi
    · exact fr.hj
    · exact fr.hk
  · simp only [w, sumAppend, rep_sum]
  · intro z hz hcz hmem
    simp only [w, List.mem_append, List.mem_replicate] at hmem
    have h01 : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
    rcases hmem with ((((⟨h0, e⟩ | ⟨h1, e⟩) | ⟨h2, e⟩) | ⟨h3, e⟩) | ⟨h4, e⟩)
    · have := atomOf_inj fr hz (by omega : 0 < 5) e; subst this; exact h0 hcz
    · have := atomOf_inj fr hz (by omega : 1 < 5) e; subst this; exact h1 hcz
    · have := atomOf_inj fr hz (by omega : 2 < 5) e; subst this; exact h2 hcz
    · have := atomOf_inj fr hz (by omega : 3 < 5) e; subst this; exact h3 hcz
    · have := atomOf_inj fr hz (by omega : 4 < 5) e; subst this; exact h4 hcz

/-- **`E102-C` Cancellation Law**: Soundness of `Chk202.Model.cancelC` in any 5-atom semigroup. -/
theorem cancelC_sound202 (fr : S.Frame a x i j k) (D : Nat → Int)
    (hsum : D 0 * a + D 1 * x + D 2 * i + D 3 * j + D 4 * k = 0)
    (hne : ∃ z, z < 5 ∧ D z ≠ 0) :
    (∃ z, z < 5 ∧ 0 < D z) ∧
    ((∃ z1, z1 < 5 ∧ ∃ z2, z2 < 5 ∧ z1 ≠ z2 ∧ D z1 < 0 ∧ D z2 < 0) ∨
     (∃ z, z < 5 ∧ D z + (betaOf fr z : Int) + 1 ≤ 0)) := by
  have ha0 := fr.ha.2.1
  have ha1 := fr.hx.2.1
  have ha2 := fr.hi.2.1
  have ha3 := fr.hj.2.1
  have ha4 := fr.hk.2.1
  have hpos_ex : ∃ z, z < 5 ∧ 0 < D z := by
    apply Classical.byContradiction
    intro hno
    have hle : ∀ z, z < 5 → D z ≤ 0 := fun z hz => by
      apply Classical.byContradiction; intro h; exact hno ⟨z, hz, by omega⟩
    obtain ⟨z0, hz0, hne0⟩ := hne
    have hlt0 : D z0 < 0 := by have := hle z0 hz0; omega
    have hprod : ∀ z, z < 5 → D z * atomOf a x i j k z ≤ 0 := fun z hz => by
      have h1 := hle z hz
      have h2 := (atomOf_atom fr z hz).2.1
      exact Int.mul_nonpos_of_nonpos_of_nonneg h1 (by omega)
    have hstrict : D z0 * atomOf a x i j k z0 < 0 := by
      have h2 := (atomOf_atom fr z0 hz0).2.1
      exact Int.mul_neg_of_neg_of_pos hlt0 h2
    have p0 := hprod 0 (by omega); have p1 := hprod 1 (by omega)
    have p2 := hprod 2 (by omega); have p3 := hprod 3 (by omega); have p4 := hprod 4 (by omega)
    simp only [atomOf] at p0 p1 p2 p3 p4
    have : z0 = 0 ∨ z0 = 1 ∨ z0 = 2 ∨ z0 = 3 ∨ z0 = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp only [atomOf] at hstrict <;> omega
  refine ⟨hpos_ex, ?_⟩
  by_cases htwo : ∃ z1, z1 < 5 ∧ ∃ z2, z2 < 5 ∧ z1 ≠ z2 ∧ D z1 < 0 ∧ D z2 < 0
  · exact .inl htwo
  · right
    -- There must exist at least one negative coordinate (since there is a positive one and sum = 0)
    have hneg_ex : ∃ z, z < 5 ∧ D z < 0 := by
      apply Classical.byContradiction
      intro hno
      have hge : ∀ z, z < 5 → 0 ≤ D z := fun z hz => by
        apply Classical.byContradiction; intro h; exact hno ⟨z, hz, by omega⟩
      obtain ⟨zp, hzp, hgtp⟩ := hpos_ex
      have hprod : ∀ z, z < 5 → 0 ≤ D z * atomOf a x i j k z := fun z hz => by
        exact Int.mul_nonneg (hge z hz) (by have := (atomOf_atom fr z hz).2.1; omega)
      have hstrict : 0 < D zp * atomOf a x i j k zp := by
        exact Int.mul_pos hgtp (atomOf_atom fr zp hzp).2.1
      have p0 := hprod 0 (by omega); have p1 := hprod 1 (by omega)
      have p2 := hprod 2 (by omega); have p3 := hprod 3 (by omega); have p4 := hprod 4 (by omega)
      simp only [atomOf] at p0 p1 p2 p3 p4
      have : zp = 0 ∨ zp = 1 ∨ zp = 2 ∨ zp = 3 ∨ zp = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp only [atomOf] at hstrict <;> omega
    obtain ⟨zn, hzn, hlt_n⟩ := hneg_ex
    -- All other coordinates are >= 0
    have hother : ∀ z, z < 5 → z ≠ zn → 0 ≤ D z := by
      intro z hz hne'
      apply Classical.byContradiction
      intro hlt
      exact htwo ⟨z, hz, zn, hzn, hne', by omega, hlt_n⟩
    -- Build word from positive coordinates != zn
    let c : Nat → Nat := fun z => if z = zn then 0 else (D z).toNat
    obtain ⟨w, hwZ, hwNot⟩ := build_word202 fr c
    have hczn : c zn = 0 := by simp [c]
    have hnotzn : atomOf a x i j k zn ∉ w := hwNot zn hzn hczn
    have hm : 0 < (-D zn).toNat := by omega
    have hval : mult (atomOf a x i j k zn) (-D zn).toNat =
        (c 0 : Int) * a + (c 1 : Int) * x + (c 2 : Int) * i + (c 3 : Int) * j + (c 4 : Int) * k := by
      rw [multValue, show ((-D zn).toNat : Int) = -D zn by omega]
      have hceq : ∀ z, z < 5 → (c z : Int) = if z = zn then 0 else D z := by
        intro z hz
        simp only [c]
        split
        · rfl
        · rename_i hne'; have := hother z hz hne'; omega
      rw [hceq 0 (by omega), hceq 1 (by omega), hceq 2 (by omega), hceq 3 (by omega), hceq 4 (by omega)]
      have : zn = 0 ∨ zn = 1 ∨ zn = 2 ∨ zn = 3 ∨ zn = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;>
        simp [atomOf, Int.neg_mul] at hsum ⊢ <;> omega
    have hcrit := betaOf_crit fr zn hzn
    have hle := S.cancel hcrit hm (hval.symm ▸ hwZ) hnotzn
    exact ⟨zn, hzn, by omega⟩

/-! ## `E99-L` & `E102-L` Coefficient Bounds and Transfer Lemmas -/

/-- Pure return equals `β z * atom z`. -/
theorem pure_return_eq202 (fr : S.Frame a x i j k) {p h : Int} {z : Nat} (hz : z < 5) :
    S.Entry p h (atomOf a x i j k z) ↔
      S.P p ∧ S.Atom h ∧ p + h = (betaOf fr z : Int) * atomOf a x i j k z := by
  rw [S.entryIff (atomOf_atom fr z hz)]
  constructor
  · rintro ⟨hp, hh, m, hm, heq⟩
    have huniq := S.criticalUnique hm (betaOf_crit fr z hz)
    have hmeq : m = betaOf fr z := by omega
    subst hmeq
    rw [multValue] at heq
    exact ⟨hp, hh, heq⟩
  · rintro ⟨hp, hh, heq⟩
    exact ⟨hp, hh, betaOf fr z, betaOf_crit fr z hz, by rw [multValue]; exact heq⟩

/-- Any pure-power factorization `p + h = m * z` (with `¬ S.P (z - h)`) has `m ≥ 2`. -/
theorem pure_word_ge_two202 (no : ∀ y w, S.Atom y → S.Atom w → ¬ S.P (y - w))
    {p h z : Int} (hp : S.P p) (hh : S.Atom h) (hz : S.Atom z)
    {c : Int} (hnn : 0 ≤ c) (heq : p + h = c * z) : 2 ≤ c := by
  have hpPos := S.pfPositive hp.1
  have hhPos := hh.2.1
  have hne0 : c ≠ 0 := by intro h0; subst h0; simp at heq; omega
  have hne1 : c ≠ 1 := by
    intro h1; subst h1; simp at heq
    exact no z h hz hh (by rw [show z - h = p by omega]; exact hp)
  omega

/-- A pure-power word `p + h = c * z` in a non-single return (that has no mixed word using `z`)
    must have `c = β z + 1`. -/
theorem pure_word_in_multi_eq_crit202 (fr : S.Frame a x i j k)
    {p h : Int} {z : Nat} (hz : z < 5)
    (hns : ¬ S.Single (p + h) (atomOf a x i j k z))
    (hnomix : ∀ w, S.Z (p + h) w → atomOf a x i j k z ∈ w → ∀ u ∈ w, u = atomOf a x i j k z)
    {c : Int} (hnn : 0 ≤ c) (heq : p + h = c * atomOf a x i j k z) :
    c = (betaOf fr z : Int) + 1 := by
  have hcrit := betaOf_crit fr z hz
  have haz := atomOf_atom fr z hz
  have hge : (betaOf fr z : Int) + 1 ≤ c := by
    apply Classical.byContradiction
    intro hlt
    have hltNat : c.toNat < betaOf fr z + 1 := by omega
    have hsg := S.shortSingle hcrit hltNat
    rw [multValue, show (c.toNat : Int) = c by omega, ← heq] at hsg
    exact hns hsg
  have hle : c ≤ (betaOf fr z : Int) + 1 := by
    apply Classical.byContradiction
    intro hgt
    obtain ⟨_, w0, ⟨hw0A, hw0Sum⟩, hw0Not⟩ := hcrit.1
    rw [multValue] at hw0Sum
    let rem := (c - (betaOf fr z + 1)).toNat
    have hremPos : 1 ≤ rem := by omega
    let w := List.replicate rem (atomOf a x i j k z) ++ w0
    have hwZ : S.Z (p + h) w := by
      refine ⟨?_, ?_⟩
      · intro u hu
        simp only [w, List.mem_append, List.mem_replicate] at hu
        rcases hu with ⟨_, rfl⟩ | hu0
        · exact haz
        · exact hw0A u hu0
      · have hrep : (List.replicate rem (atomOf a x i j k z)).sum = (rem : Int) * atomOf a x i j k z := by
          induction rem with
          | zero => simp
          | succ n ih => rw [List.replicate_succ, List.sum_cons, ih]; simp [Int.add_mul]; omega
        rw [sumAppend, hrep, hw0Sum, show (rem : Int) = c - (betaOf fr z + 1) by omega]
        rw [heq]; simp [Int.sub_mul, Int.add_mul]
    have hzIn : atomOf a x i j k z ∈ w := by
      simp only [w, List.mem_append, List.mem_replicate]
      exact .inl ⟨by omega, trivial⟩
    have hw0Nonempty : w0 ≠ [] := by
      intro hnil; subst hnil; simp at hw0Sum
      have h1 := haz.2.1; have h2 := betaOf_pos fr z hz; have := Int.mul_pos (by omega : (0 : Int) < betaOf fr z + 1) h1; omega
    cases hw0 : w0 with
    | nil => exact hw0Nonempty hw0
    | cons u us =>
      have huIn : u ∈ w := by simp [w, hw0]
      have huEq := hnomix w hwZ hzIn u huIn
      exact hw0Not (by rw [hw0, ← huEq]; simp)
  omega

/-- Same-layer pure return forces `c ≤ β z - 1` on any other input `h ≠ b`. -/
theorem coeff_lt_beta_same_layer202 (fr : S.Frame a x i j k)
    {p h b : Int} {z : Nat} (hz : z < 5) (hh : S.Atom h) (hb : S.Atom b) (hne : h ≠ b)
    (hent : S.Entry p b (atomOf a x i j k z))
    {c rest : Int} (hrest : S.mem rest) (heq : p + h = c * atomOf a x i j k z + rest) :
    c ≤ (betaOf fr z : Int) - 1 := by
  have haz := atomOf_atom fr z hz
  have hpb := ((pure_return_eq202 fr hz).mp hent).2.2
  apply Classical.byContradiction
  intro hge
  have hrem : S.mem ((c - betaOf fr z) * atomOf a x i j k z + rest) := by
    have hm : S.mem ((c - betaOf fr z) * atomOf a x i j k z) := by
      rw [show (c - betaOf fr z) * atomOf a x i j k z =
          mult (atomOf a x i j k z) (c - betaOf fr z).toNat by
        rw [multValue, show ((c - betaOf fr z).toNat : Int) = c - betaOf fr z by omega]]
      exact S.mult_mem haz.1 _
    exact S.add hm hrest
  have hdiff : h = b + ((c - betaOf fr z) * atomOf a x i j k z + rest) := by
    simp only [Int.sub_mul] at *; omega
  have hpos : 0 < (c - betaOf fr z) * atomOf a x i j k z + rest := by
    have := S.pos hrem
    by_cases h0 : (c - betaOf fr z) * atomOf a x i j k z + rest = 0
    · exact absurd (by omega : h = b) hne
    · omega
  rcases hh.2.2 b _ hb.1 hrem hdiff with h0 | h0 <;> have := hb.2.1 <;> omega

/-- Missing `b ∈ K_z` (when `p + h ≠ D_z`) forces `c ≤ β z - 1`. -/
theorem coeff_lt_beta_missing_K202 (fr : S.Frame a x i j k)
    {p h q b : Int} {z : Nat} (hz : z < 5)
    (hent : S.Entry q b (atomOf a x i j k z))
    (hnd : p + h ≠ (betaOf fr z : Int) * atomOf a x i j k z)
    (hnot : ¬ S.Uses (p + h) b)
    {c rest : Int} (hrest : S.mem rest) (heq : p + h = c * atomOf a x i j k z + rest) :
    c ≤ (betaOf fr z : Int) - 1 := by
  have haz := atomOf_atom fr z hz
  have hqb := ((pure_return_eq202 fr hz).mp hent).2.2
  apply Classical.byContradiction
  intro hge
  let W := (c - betaOf fr z) * atomOf a x i j k z + rest
  have hWmem : S.mem W := by
    have hm : S.mem ((c - betaOf fr z) * atomOf a x i j k z) := by
      rw [show (c - betaOf fr z) * atomOf a x i j k z =
          mult (atomOf a x i j k z) (c - betaOf fr z).toNat by
        rw [multValue, show ((c - betaOf fr z).toNat : Int) = c - betaOf fr z by omega]]
      exact S.mult_mem haz.1 _
    exact S.add hm hrest
  have hph : p + h = (betaOf fr z : Int) * atomOf a x i j k z + W := by
    simp only [W, Int.sub_mul]; omega
  have hWpos : 0 < W := by
    have := S.pos hWmem
    by_cases h0 : W = 0
    · exact absurd (by omega : p + h = (betaOf fr z : Int) * atomOf a x i j k z) hnd
    · omega
  have hqW : S.mem (q + W) := hent.1.1.2 W hWmem hWpos
  apply hnot
  unfold Uses
  exact S.via hqW (by omega)

/-- Even without `p + h ≠ D_z`, missing `b ∈ K_z` still forces `c ≤ β z`. -/
theorem coeff_le_beta_missing_K202 (fr : S.Frame a x i j k)
    {p h q b : Int} {z : Nat} (hz : z < 5)
    (hent : S.Entry q b (atomOf a x i j k z))
    (hnot : ¬ S.Uses (p + h) b)
    {c rest : Int} (hrest : S.mem rest) (heq : p + h = c * atomOf a x i j k z + rest) :
    c ≤ (betaOf fr z : Int) := by
  by_cases hnd : p + h = (betaOf fr z : Int) * atomOf a x i j k z
  · have hposRest := S.pos hrest
    have hazPos := (atomOf_atom fr z hz).2.1
    apply Classical.byContradiction
    intro hgt
    have hmul : (betaOf fr z : Int) * atomOf a x i j k z < c * atomOf a x i j k z :=
      Int.mul_lt_mul_of_pos_right (by omega) hazPos
    omega
  · have := coeff_lt_beta_missing_K202 fr hz hent hnd hnot hrest heq
    omega

/-- Missing `t ∈ U(C_z)` forces `c ≤ β z`. -/
theorem coeff_le_beta_missing_C202 (fr : S.Frame a x i j k)
    {v t : Int} {z : Nat} (hz : z < 5)
    (hct : S.Uses (((betaOf fr z : Int) + 1) * atomOf a x i j k z) t)
    (hnot : ¬ S.Uses v t)
    {c rest : Int} (hrest : S.mem rest) (heq : v = c * atomOf a x i j k z + rest) :
    c ≤ (betaOf fr z : Int) := by
  have haz := atomOf_atom fr z hz
  apply Classical.byContradiction
  intro hge
  let rem := (c - (betaOf fr z + 1)) * atomOf a x i j k z + rest
  have hrem : S.mem rem := by
    have hm : S.mem ((c - (betaOf fr z + 1)) * atomOf a x i j k z) := by
      rw [show (c - (betaOf fr z + 1)) * atomOf a x i j k z =
          mult (atomOf a x i j k z) (c - (betaOf fr z + 1)).toNat by
        rw [multValue, show ((c - (betaOf fr z + 1)).toNat : Int) = c - (betaOf fr z + 1) by omega]]
      exact S.mult_mem haz.1 _
    exact S.add hm hrest
  apply hnot
  unfold Uses at hct ⊢
  exact S.via (S.add hct hrem) (by simp only [rem, Int.sub_mul, Int.add_mul] at *; omega)

/-- Every `b ∈ K_z` and every `t ∈ U(q + z)` (for `S.Entry q b z`) lies in `U(C_z)`. -/
theorem crit_uses_of_entry202 (fr : S.Frame a x i j k) {q b : Int} {z : Nat} (hz : z < 5)
    (hent : S.Entry q b (atomOf a x i j k z)) :
    S.Uses (((betaOf fr z : Int) + 1) * atomOf a x i j k z) (atomOf a x i j k z) ∧
    S.Uses (((betaOf fr z : Int) + 1) * atomOf a x i j k z) b ∧
    (∀ t, S.Uses (q + atomOf a x i j k z) t →
      S.Uses (((betaOf fr z : Int) + 1) * atomOf a x i j k z) t) := by
  have haz := atomOf_atom fr z hz
  have hqb := ((pure_return_eq202 fr hz).mp hent).2.2
  refine ⟨?_, ?_, ?_⟩
  · unfold Uses
    have : ((betaOf fr z : Int) + 1) * atomOf a x i j k z - atomOf a x i j k z =
        mult (atomOf a x i j k z) (betaOf fr z) := by rw [multValue]; simp [Int.add_mul]
    rw [this]; exact S.mult_mem haz.1 _
  · unfold Uses
    have hqz : S.mem (q + atomOf a x i j k z) := hent.1.1.2 _ haz.1 haz.2.1
    exact S.via hqz (by simp [Int.add_mul]; omega)
  · intro t ht
    unfold Uses at ht ⊢
    exact S.via (S.add ht hent.2.1.1) (by simp [Int.add_mul]; omega)

/-- For any edge `z` (two distinct inputs `h1 ≠ h2` in `K_z`), `|U(C_z)| ≥ 3`,
    so `U(C_z)` cannot be contained in any 2-element set `{u, v}`. -/
theorem crit_not_subset_two_edge202 (fr : S.Frame a x i j k)
    {p1 h1 p2 h2 : Int} {z : Nat} (hz : z < 5)
    (e1 : S.Entry p1 h1 (atomOf a x i j k z)) (e2 : S.Entry p2 h2 (atomOf a x i j k z))
    (hne : h1 ≠ h2) (u v : Int) :
    ∃ t, S.Atom t ∧ S.Uses (((betaOf fr z : Int) + 1) * atomOf a x i j k z) t ∧ t ≠ u ∧ t ≠ v := by
  have haz := atomOf_atom fr z hz
  have ⟨cz, ch1, _⟩ := crit_uses_of_entry202 fr hz e1
  have ⟨_, ch2, _⟩ := crit_uses_of_entry202 fr hz e2
  have h1ne : h1 ≠ atomOf a x i j k z := fun h => by
    have u := S.atSingle e1.1.1 e1.2.1 e1.2.2; rw [← h] at u; exact S.noLoop e1.1.1 h1 u
  have h2ne : h2 ≠ atomOf a x i j k z := fun h => by
    have u := S.atSingle e2.1.1 e2.2.1 e2.2.2; rw [← h] at u; exact S.noLoop e2.1.1 h2 u
  by_cases hzu : atomOf a x i j k z ≠ u ∧ atomOf a x i j k z ≠ v
  · exact ⟨atomOf a x i j k z, haz, cz, hzu.1, hzu.2⟩
  · by_cases h1u : h1 ≠ u ∧ h1 ≠ v
    · exact ⟨h1, e1.2.1, ch1, h1u.1, h1u.2⟩
    · refine ⟨h2, e2.2.1, ch2, ?_, ?_⟩ <;> omega

/-- For a stamp `y` of a colour `{p, q}` whose ONLY other column is an edge `x`, `|U(C_y)| ≥ 3`. -/
theorem crit_not_subset_two_stamp202 (fr : S.Frame a x i j k)
    {p h : Int} {y ex : Nat} (hy : y < 5) (hex : ex < 5)
    (ey : S.Entry p h (atomOf a x i j k y))
    (honly : ∀ b, S.Atom b → S.Entry p (atomOf a x i j k y) b → b = atomOf a x i j k ex)
    {r1 b1 r2 b2 : Int}
    (ex1 : S.Entry r1 b1 (atomOf a x i j k ex)) (ex2 : S.Entry r2 b2 (atomOf a x i j k ex))
    (hbne : b1 ≠ b2) (u v : Int) :
    ∃ t, S.Atom t ∧ S.Uses (((betaOf fr y : Int) + 1) * atomOf a x i j k y) t ∧ t ≠ u ∧ t ≠ v := by
  have hay := atomOf_atom fr y hy
  have hax := atomOf_atom fr ex hex
  have ⟨cy, ch, hpy⟩ := crit_uses_of_entry202 fr hy ey
  have hhne : h ≠ atomOf a x i j k y := fun e => by
    have u := S.atSingle ey.1.1 ey.2.1 ey.2.2; rw [← e] at u; exact S.noLoop ey.1.1 h u
  by_cases hsg : S.Single (p + atomOf a x i j k y) h
  · -- Then p + y = D_h, so h = atom ex, and C_y = C_ex (which is an edge!)
    have hent_h : S.Entry p (atomOf a x i j k y) h := ⟨ey.1, hay, hsg⟩
    have hheq : h = atomOf a x i j k ex := honly h ey.2.1 hent_h
    have hpyEq := ((pure_return_eq202 fr hex).mp (hheq ▸ hent_h)).2.2
    have hphEq := ((pure_return_eq202 fr hy).mp ey).2.2
    have hCeq : ((betaOf fr y : Int) + 1) * atomOf a x i j k y =
                ((betaOf fr ex : Int) + 1) * atomOf a x i j k ex := by
      rw [hheq] at hphEq; simp [Int.add_mul]; omega
    rw [hCeq]
    exact crit_not_subset_two_edge202 fr hex ex1 ex2 hbne u v
  · -- Not single h, so there is t ∈ U(p + y) with t ≠ h (and t ≠ y by noLoop!)
    have hex_t : ∃ t, S.Atom t ∧ S.Uses (p + atomOf a x i j k y) t ∧ t ≠ h := by
      apply Classical.byContradiction
      intro hno
      exact hsg (fun t ht ut => Classical.byContradiction (fun hne => hno ⟨t, ht, ut, hne⟩))
    obtain ⟨t, ht, ut, hth⟩ := hex_t
    have hty : t ≠ atomOf a x i j k y := fun e => S.noLoop ey.1.1 (atomOf a x i j k y) (e ▸ ut)
    have hct := hpy t ut
    by_cases h1 : atomOf a x i j k y ≠ u ∧ atomOf a x i j k y ≠ v
    · exact ⟨atomOf a x i j k y, hay, cy, h1.1, h1.2⟩
    · by_cases h2 : h ≠ u ∧ h ≠ v
      · exact ⟨h, ey.2.1, ch, h2.1, h2.2⟩
      · refine ⟨t, ht, hct, ?_, ?_⟩ <;> omega

/-- If a 2-support return `p + h` with `U(p + h) = {z, w}` splits (`p + h = C_z = C_w`)
    and `z` is non-empty (`S.Entry g b z`), then `b = w` and `S.Entry g z w`! -/
theorem split_two_support_K202 (fr : S.Frame a x i j k)
    {p h g b : Int} {z w : Nat} (hz : z < 5) (hw : w < 5) (hzw : z ≠ w)
    (hU : ∀ t, S.Atom t → S.Uses (p + h) t → t = atomOf a x i j k z ∨ t = atomOf a x i j k w)
    (hCz : p + h = ((betaOf fr z : Int) + 1) * atomOf a x i j k z)
    (hent : S.Entry g b (atomOf a x i j k z)) :
    b = atomOf a x i j k w ∧ S.Entry g (atomOf a x i j k z) (atomOf a x i j k w) := by
  have haz := atomOf_atom fr z hz
  have haw := atomOf_atom fr w hw
  have hzne : atomOf a x i j k z ≠ atomOf a x i j k w := fun e => hzw (atomOf_inj fr hz hw e)
  have ⟨_, hcb, hgz⟩ := crit_uses_of_entry202 fr hz hent
  rw [← hCz] at hcb hgz
  have hbz : b ≠ atomOf a x i j k z := fun e => by
    have u := S.atSingle hent.1.1 hent.2.1 hent.2.2; rw [← e] at u; exact S.noLoop hent.1.1 b u
  have hbw : b = atomOf a x i j k w := by
    rcases hU b hent.2.1 hcb with e | e
    · exact absurd e hbz
    · exact e
  refine ⟨hbw, hent.1, haz, ?_⟩
  intro t ht ut
  have hut := hgz t ut
  rcases hU t ht hut with rfl | rfl
  · exact absurd ut (S.noLoop hent.1.1 (atomOf a x i j k z))
  · rfl

/-- **`E102-L` Transfer Equivalence**: `p + a = r + i` implies `i ∈ U(p + h) ↔ a ∈ U(r + h)`. -/
theorem transfer_uses_iff202 {p r a i h : Int} (heq : p + a = r + i) :
    S.Uses (p + h) i ↔ S.Uses (r + h) a := by
  unfold Uses
  have : p + h - i = r + h - a := by omega
  rw [this]

/-- **`E102-L` Transfer Moving Bound**: if `p + a = r + i` and `¬ S.Uses (r + h) i`,
    then any factorization of `p + h` has `i`-coefficient `≤ 1`. -/
theorem transfer_moving_le_one202 {p r a i h ci rest : Int}
    (heq : p + a = r + i) (ha : S.Atom a) (hi : S.Atom i) (hnot : ¬ S.Uses (r + h) i)
    (hrest : S.mem rest) (hfac : p + h = ci * i + rest) : ci ≤ 1 := by
  apply Classical.byContradiction
  intro hge
  have hrem : S.mem ((ci - 2) * i) := by
    rw [show (ci - 2) * i = mult i (ci - 2).toNat by
      rw [multValue, show ((ci - 2).toNat : Int) = ci - 2 by omega]]
    exact S.mult_mem hi.1 _
  apply hnot
  unfold Uses
  exact S.via (S.add (S.add hrem ha.1) hrest) (by simp only [Int.sub_mul] at *; omega)

/-- **`E102-L` Transfer Co-occurrence Exclusion**: if `p + a = r + i`, `¬ S.Uses (r + h) t`,
    and a factorization of `p + h` has `ci ≥ 1`, then its `t`-coefficient `ct = 0`. -/
theorem transfer_other_eq_zero202 {p r a i h t ci ct rest : Int}
    (heq : p + a = r + i) (ha : S.Atom a) (hi : S.Atom i) (ht : S.Atom t)
    (hnot : ¬ S.Uses (r + h) t) (hci : 1 ≤ ci) (hct : 0 ≤ ct)
    (hrest : S.mem rest) (hfac : p + h = ci * i + ct * t + rest) : ct = 0 := by
  apply Classical.byContradiction
  intro hne
  have hm1 : S.mem ((ci - 1) * i) := by
    rw [show (ci - 1) * i = mult i (ci - 1).toNat by
      rw [multValue, show ((ci - 1).toNat : Int) = ci - 1 by omega]]
    exact S.mult_mem hi.1 _
  have hm2 : S.mem ((ct - 1) * t) := by
    rw [show (ct - 1) * t = mult t (ct - 1).toNat by
      rw [multValue, show ((ct - 1).toNat : Int) = ct - 1 by omega]]
    exact S.mult_mem ht.1 _
  apply hnot
  unfold Uses
  exact S.via (S.add (S.add (S.add hm1 hm2) ha.1) hrest) (by simp only [Int.sub_mul] at *; omega)

/-- **`NoCross` Reflection Exclusion**: `p + q = F` and `S.Uses (p + h) z` implies `¬ S.Uses (q + z) h`. -/
theorem nocross_uses202 {p q h z : Int} (hpq : p + q = S.F)
    (hu : S.Uses (p + h) z) : ¬ S.Uses (q + z) h := by
  intro hv
  exact S.gap (S.via (S.add hu hv) (by omega))

/-- **`E93-D` Critical Filter (3-support two-word difference)**:
    If `w1, w2` are two factorizations of the SAME value `v` with `U(v) ⊆ S3` (`|S3| = 3`),
    each having a private atom not in the other, then there is an atom `z` in the symmetric
    difference of their supports such that `U(C_z) ⊆ U(v)`! -/
theorem critical_diff202 (fr : S.Frame a x i j k) {v : Int}
    (c1 c2 : Nat → Int)
    (h1nn : ∀ z, z < 5 → 0 ≤ c1 z) (h2nn : ∀ z, z < 5 → 0 ≤ c2 z)
    (hv1 : v = c1 0 * a + c1 1 * x + c1 2 * i + c1 3 * j + c1 4 * k)
    (hv2 : v = c2 0 * a + c2 1 * x + c2 2 * i + c2 3 * j + c2 4 * k)
    {u1 u2 : Nat} (hu1 : u1 < 5) (hu2 : u2 < 5) (h12 : u1 ≠ u2)
    (hp1 : 0 < c1 u1 ∧ c2 u1 = 0) (hp2 : 0 < c2 u2 ∧ c1 u2 = 0)
    (hsub3 : ∃ u3, u3 < 5 ∧ ∀ z, z < 5 → (0 < c1 z ∨ 0 < c2 z) → z = u1 ∨ z = u2 ∨ z = u3) :
    ∃ z, z < 5 ∧ ((0 < c1 z ∧ c2 z = 0) ∨ (0 < c2 z ∧ c1 z = 0)) ∧
      ∀ t, S.Atom t → S.Uses (((betaOf fr z : Int) + 1) * atomOf a x i j k z) t → S.Uses v t := by
  obtain ⟨u3, hu3, h3⟩ := hsub3
  -- Consider D = c1 - c2; D u1 > 0, D u2 < 0, and every z ∉ {u1, u2, u3} has D z = 0!
  let D : Nat → Int := fun z => c1 z - c2 z
  have hDsum : D 0 * a + D 1 * x + D 2 * i + D 3 * j + D 4 * k = 0 := by
    simp only [D, Int.sub_mul]; omega
  have hDzero : ∀ z, z < 5 → z ≠ u1 → z ≠ u2 → z ≠ u3 → D z = 0 := by
    intro z hz n1 n2 n3
    have h1z : c1 z = 0 := by
      apply Classical.byContradiction; intro hne
      have hpos : 0 < c1 z := by have := h1nn z hz; omega
      rcases h3 z hz (.inl hpos) with rfl | rfl | rfl <;> contradiction
    have h2z : c2 z = 0 := by
      apply Classical.byContradiction; intro hne
      have hpos : 0 < c2 z := by have := h2nn z hz; omega
      rcases h3 z hz (.inr hpos) with rfl | rfl | rfl <;> contradiction
    simp [D, h1z, h2z]
  -- Helper: if D z <= -(beta z + 1), then c2 z >= beta z + 1 (since c1 z >= 0), so U(C_z) ⊆ U(v)!
  have ofNeg : ∀ z, z < 5 → D z + (betaOf fr z : Int) + 1 ≤ 0 →
      ∀ t, S.Atom t → S.Uses (((betaOf fr z : Int) + 1) * atomOf a x i j k z) t → S.Uses v t := by
    intro z hz hle t _ hct
    have hc1 := h1nn z hz
    have hc2 : (betaOf fr z : Int) + 1 ≤ c2 z := by simp only [D] at hle; omega
    -- Write v = c2 z * atom z + rest2
    let cRest : Nat → Int := fun w => if w = z then 0 else c2 w
    have hrest : S.mem (cRest 0 * a + cRest 1 * x + cRest 2 * i + cRest 3 * j + cRest 4 * k) :=
      cone_sound202 fr cRest (fun w hw => by
        by_cases hwz : w = z
        · simp [cRest, hwz]
        · simp [cRest, hwz]; exact h2nn w hw)
    have hveq : v = c2 z * atomOf a x i j k z +
        (cRest 0 * a + cRest 1 * x + cRest 2 * i + cRest 3 * j + cRest 4 * k) := by
      have : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [cRest, atomOf] at hv2 ⊢ <;> omega
    apply Classical.byContradiction
    intro hnot
    have := coeff_le_beta_missing_C202 fr hz hct hnot hrest hveq
    omega
  have ofPos : ∀ z, z < 5 → (betaOf fr z : Int) + 1 ≤ D z →
      ∀ t, S.Atom t → S.Uses (((betaOf fr z : Int) + 1) * atomOf a x i j k z) t → S.Uses v t := by
    intro z hz hge t _ hct
    have hc2 := h2nn z hz
    have hc1 : (betaOf fr z : Int) + 1 ≤ c1 z := by simp only [D] at hge; omega
    let cRest : Nat → Int := fun w => if w = z then 0 else c1 w
    have hrest : S.mem (cRest 0 * a + cRest 1 * x + cRest 2 * i + cRest 3 * j + cRest 4 * k) :=
      cone_sound202 fr cRest (fun w hw => by
        by_cases hwz : w = z
        · simp [cRest, hwz]
        · simp [cRest, hwz]; exact h1nn w hw)
    have hveq : v = c1 z * atomOf a x i j k z +
        (cRest 0 * a + cRest 1 * x + cRest 2 * i + cRest 3 * j + cRest 4 * k) := by
      have : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [cRest, atomOf] at hv1 ⊢ <;> omega
    apply Classical.byContradiction
    intro hnot
    have := coeff_le_beta_missing_C202 fr hz hct hnot hrest hveq
    omega
  -- Split on sign of D u3:
  -- If D u3 >= 0, then u2 is the ONLY negative coordinate of D -> D u2 <= -(beta u2 + 1)!
  -- If D u3 < 0, then u1 is the ONLY positive coordinate of D -> (-D) u1 <= -(beta u1 + 1), i.e., D u1 >= beta u1 + 1!
  by_cases h3ge : 0 ≤ D u3
  · have hDne : ∃ z, z < 5 ∧ D z ≠ 0 := ⟨u1, hu1, by simp [D]; omega⟩
    obtain ⟨_, hneg⟩ := cancelC_sound202 fr D hDsum hDne
    have honly_u2 : ∀ z, z < 5 → D z < 0 → z = u2 := by
      intro z hz hlt
      by_cases e1 : z = u1
      · subst e1; simp only [D] at hlt; omega
      · by_cases e2 : z = u2
        · exact e2
        · by_cases e3 : z = u3
          · subst e3; omega
          · have := hDzero z hz e1 e2 e3; omega
    rcases hneg with ⟨z1, hz1, z2, hz2, hne12, hlt1, hlt2⟩ | ⟨z, hz, hle⟩
    · exact absurd ((honly_u2 z1 hz1 hlt1).trans (honly_u2 z2 hz2 hlt2).symm) hne12
    · have hlt : D z < 0 := by have := betaOf_pos fr z hz; omega
      have hzeq := honly_u2 z hz hlt
      rw [hzeq] at hle
      exact ⟨u2, hu2, .inr hp2, ofNeg u2 hu2 hle⟩
  · -- D u3 < 0: apply cancelC to -D, where u1 is the ONLY negative coordinate of -D!
    let E : Nat → Int := fun z => -D z
    have hEsum : E 0 * a + E 1 * x + E 2 * i + E 3 * j + E 4 * k = 0 := by
      simp only [E, Int.neg_mul]; omega
    have hEne : ∃ z, z < 5 ∧ E z ≠ 0 := ⟨u1, hu1, by simp [E, D]; omega⟩
    obtain ⟨_, hneg⟩ := cancelC_sound202 fr E hEsum hEne
    have honly_u1 : ∀ z, z < 5 → E z < 0 → z = u1 := by
      intro z hz hlt
      by_cases e1 : z = u1
      · exact e1
      · by_cases e2 : z = u2
        · subst e2; simp only [E, D] at hlt; omega
        · by_cases e3 : z = u3
          · subst e3; simp only [E] at hlt; omega
          · have := hDzero z hz e1 e2 e3; simp only [E] at hlt; omega
    rcases hneg with ⟨z1, hz1, z2, hz2, hne12, hlt1, hlt2⟩ | ⟨z, hz, hle⟩
    · exact absurd ((honly_u1 z1 hz1 hlt1).trans (honly_u1 z2 hz2 hlt2).symm) hne12
    · have hlt : E z < 0 := by have := betaOf_pos fr z hz; omega
      have hzeq := honly_u1 z hz hlt
      rw [hzeq] at hle
      have hge : (betaOf fr u1 : Int) + 1 ≤ D u1 := by simp only [E] at hle; omega
      exact ⟨u1, hu1, .inl hp1, ofPos u1 hu1 hge⟩

/-- Generalized `|U(C_y)| ≥ 3` for any column `y` whose owner `p` has no other non-edge column:
    if `S.Entry p h y` and every `S.Entry p y b` lands in some edge column `z` (two distinct inputs),
    then `U(C_y)` cannot be contained in any 2-element set `{u, v}`. -/
theorem crit_not_subset_two_of_only_edges202 (fr : S.Frame a x i j k)
    {p h : Int} {y : Nat} (hy : y < 5)
    (ey : S.Entry p h (atomOf a x i j k y))
    (honly : ∀ b, S.Atom b → S.Entry p (atomOf a x i j k y) b →
      ∃ ex, ex < 5 ∧ b = atomOf a x i j k ex ∧
        ∃ r1 b1 r2 b2, S.Entry r1 b1 (atomOf a x i j k ex) ∧
          S.Entry r2 b2 (atomOf a x i j k ex) ∧ b1 ≠ b2)
    (u v : Int) :
    ∃ t, S.Atom t ∧ S.Uses (((betaOf fr y : Int) + 1) * atomOf a x i j k y) t ∧ t ≠ u ∧ t ≠ v := by
  have hay := atomOf_atom fr y hy
  have ⟨cy, ch, hpy⟩ := crit_uses_of_entry202 fr hy ey
  have hhne : h ≠ atomOf a x i j k y := fun e => by
    have w := S.atSingle ey.1.1 ey.2.1 ey.2.2; rw [← e] at w; exact S.noLoop ey.1.1 h w
  by_cases hsg : S.Single (p + atomOf a x i j k y) h
  · have hent_h : S.Entry p (atomOf a x i j k y) h := ⟨ey.1, hay, hsg⟩
    obtain ⟨ex, hex, hheq, r1, b1, r2, b2, ex1, ex2, hbne⟩ := honly h ey.2.1 hent_h
    have hpyEq := ((pure_return_eq202 fr hex).mp (hheq ▸ hent_h)).2.2
    have hphEq := ((pure_return_eq202 fr hy).mp ey).2.2
    have hCeq : ((betaOf fr y : Int) + 1) * atomOf a x i j k y =
                ((betaOf fr ex : Int) + 1) * atomOf a x i j k ex := by
      rw [hheq] at hphEq; simp [Int.add_mul]; omega
    rw [hCeq]
    exact crit_not_subset_two_edge202 fr hex ex1 ex2 hbne u v
  · have hex_t : ∃ t, S.Atom t ∧ S.Uses (p + atomOf a x i j k y) t ∧ t ≠ h := by
      apply Classical.byContradiction
      intro hno
      exact hsg (fun t ht ut => Classical.byContradiction (fun hne => hno ⟨t, ht, ut, hne⟩))
    obtain ⟨t, ht, ut, hth⟩ := hex_t
    have hty : t ≠ atomOf a x i j k y := fun e => S.noLoop ey.1.1 (atomOf a x i j k y) (e ▸ ut)
    have hct := hpy t ut
    by_cases h1 : atomOf a x i j k y ≠ u ∧ atomOf a x i j k y ≠ v
    · exact ⟨atomOf a x i j k y, hay, cy, h1.1, h1.2⟩
    · by_cases h2 : h ≠ u ∧ h ≠ v
      · exact ⟨h, ey.2.1, ch, h2.1, h2.2⟩
      · refine ⟨t, ht, hct, ?_, ?_⟩ <;> omega

/-- Swap the last two atoms `j ↔ k` in a frame (used for canonical table symmetry). -/
theorem frame_swapJK202 (fr : S.Frame a x i j k) : S.Frame a x i k j := by
  refine ⟨fr.ha, fr.hx, fr.hi, fr.hk, fr.hj, ?_, ?_⟩
  · intro z hz
    rcases fr.gen z hz with h | h | h | h | h <;> simp [h]
  · have hp : [a, x, i, j, k].Perm [a, x, i, k, j] :=
      (((List.Perm.swap k j []).cons i).cons x).cons a
    exact hp.nodup_iff.mp fr.nd

end
end P20.NS
