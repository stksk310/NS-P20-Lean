module

public import P20.ThreeInput.Last115
public import P20.NonAS.Exchange.SymDisp119
public import P20.NonAS.Exchange.Final119
public import P20.Owned.Own120
public import P20.SingleCell.FormA125
public import P20.SingleCell.FormBB125

@[expose] public section

/-!
# E201C Final201: Unified Final Connection for NS-P20

Joins six independently verified Lean 4.19.0 branches over `E113` + `E114`:
- `E115` (`lastCase115` : `LastCase114`)
- `E119X` (`exchangeCase119` : `ExchangeCase`)
- `E117A` + `E120A` (`owned120` : `Owned117`, `reduce120`)
- `E124P` (`noPaired124`, `singleCell124`)
- `E125H` (`schemaA_H125`, `schemaB_H125`, `schemaC_H125`, `noFormA125`, `noFormBB125`)

Reduces `P20.Goal` to four completely decoupled obligations:
- `NoSingleCell201` (or `NoCell88_201` / `Twice201`)
- `NN201`
- `MN201`
- `AlignedVisible107`
-/

namespace P20.NS
noncomputable section
open Classical

/-- Remaining `twice` obligation from `Rest120`. -/
def Twice201 : Prop :=
  ∀ S : NS, ∀ l g, S.LargeAS l g → S.Visible107 l g → S.NoCross → S.TwoInputs g →
    ∀ p ∈ l, S.Low p → 2 ≤ S.seen g p

/-- Remaining `nn` obligation from `Rest120` (E99 / E102-B). -/
def NN201 : Prop :=
  ∀ S : NS, ∀ l g, S.LargeAS l g → S.Visible107 l g → S.NoCross → S.TwoInputs g →
    ∀ p ∈ l, ∀ q ∈ l, S.NNEnd l g p → S.NNEnd l g q → p = q

/-- Remaining `mn` obligation from `Rest120` (E99 / E102-B). -/
def MN201 : Prop :=
  ∀ S : NS, ∀ l g, S.LargeAS l g → S.Visible107 l g → S.NoCross → S.TwoInputs g →
    l.length = 5 → num g (S.mark l) = 1 → num g S.CenterAt = 2 → S.edge l →
    ∀ p ∈ l, S.Low p → ¬ S.Thin l g p

/-- Single-cell impossibility expressed directly in E125H's `SingleCell125` structure
    (where `noFormA125` and `noFormBB125` are already proved unconditionally). -/
def NoSingleCell201 : Prop :=
  ∀ S : NS, ∀ l g p q a x i j k m, S.SingleCell125 l g p q a x i j k m → False

/-- Single-cell impossibility expressed in the exact 9-field `Cell88` interface
    returned by E124P's `singleCell124` (directly compatible with E123A's `Cell123.lean`). -/
def NoCell88_201 : Prop :=
  ∀ S : NS, ∀ l g, S.LargeAS l g → S.NoCross →
    ∀ r a x i j k,
      S.AS →
      S.Frame a x i j k →
      S.P r →
      r + r ≠ S.F →
      S.Entry r a x →
      (∀ s y, S.Entry r s y → s = a) →
      (∀ s y, ¬ S.Entry (S.F - r) s y) →
      (∀ h, S.Atom h → S.P (r + a - h) → h = a) →
      (∀ y z, S.Atom y → S.Atom z → ¬ S.P (y - z)) →
      False

/-- Every low colour in a crossing-free large AS configuration appears in at least one column,
    directly from E120A's `owned120` (no `Visible107` hypothesis required). -/
theorem seenGeOne201 {S : NS} {l g : List Int} {p : Int}
    (t : S.LargeAS l g) (nc : S.NoCross) (mp : p ∈ l) (lo : S.Low p) :
    1 ≤ S.seen g p := by
  have o := S.owned120 t nc p mp (Int.le_of_lt lo)
  have hle : num g (S.exclusive113 p) ≤ S.seen g p := by
    unfold seen
    apply numMono
    intro z _ ez
    obtain ⟨_, ⟨r, i, orEq, er⟩, _⟩ := ez
    refine ⟨lo, ?_⟩
    rcases orEq with rfl | rfl
    · exact .inl ⟨i, er⟩
    · exact .inr ⟨i, er⟩
  omega

/-- `NoSingleCell201` implies `Twice201` via E120A's `owned120` and E124P's `singleCell124`
    (packaged as `SingleCell125.ofSeenOne`). -/
theorem twiceOfNoSingleCell201 (h : NoSingleCell201) : Twice201 := by
  intro S l g t _ nc _ p mp lo
  have h1 := seenGeOne201 t nc mp lo
  by_cases h2 : 2 ≤ S.seen g p
  · exact h2
  · exfalso
    have one : S.seen g p = 1 := by omega
    obtain ⟨p', q', a, x, i, j, k, m, _, C⟩ := SingleCell125.ofSeenOne S t nc mp lo one
    exact h S l g p' q' a x i j k m C

/-- `NoCell88_201` implies `NoSingleCell201` (and hence `Twice201`), giving a 1-line bridge
    for E123A's `Cell88` pipeline. -/
theorem noSingleCellOfCell88_201 (h : NoCell88_201) : NoSingleCell201 := by
  intro S l g p q a x i j k m C
  exact h S l g C.t C.nc p a x i j k C.t.asym C.fr C.hp (by have := C.pq; have := C.pqNe; omega)
    C.cell C.onlyP (by have := C.pq; rw [show S.F - p = q by omega]; exact C.onlyQ)
    C.kx C.t.no

/-- `NoCell88_201` implies `Twice201` directly via `E124P`'s `singleCell124`. -/
theorem twiceOfCell88_201 (h : NoCell88_201) : Twice201 :=
  twiceOfNoSingleCell201 (noSingleCellOfCell88_201 h)

/-- **Unified Final Connection (E115 + E119X + E117A + E120A)**:
    `LastCase114`, `ExchangeCase`, and `Owned117` are all closed unconditionally.
    Only `AfterTwo120` (`twice`, `nn`, `mn`) and `AlignedVisible107` remain. -/
theorem reduce201 (w : AfterTwo120) (a : AlignedVisible107) : P20.Goal :=
  reduce120 lastCase115 w a exchangeCase119

/-- Cross-check of `reduce201` routing through E115's `reduce115` and E117A's `afterTwoIff117`. -/
theorem reduce201Via115 (w : AfterTwo120) (a : AlignedVisible107) : P20.Goal :=
  reduce115 (afterTwoIff117.mp (afterTwo120 w)) a exchangeCase119

/-- Cross-check of `reduce201` routing through E119X's `reduce119`. -/
theorem reduce201Via119 (w : AfterTwo120) (a : AlignedVisible107) : P20.Goal :=
  reduce119 lastCase115 (afterTwoIff117.mp (afterTwo120 w)) a

/-- **Decoupled 4-obligation reduction of `P20.Goal`**: splits `AfterTwo120` into
    `Twice201`, `NN201`, `MN201`, plus `AlignedVisible107`. -/
theorem reduce201Split (tw : Twice201) (nn : NN201) (mn : MN201) (a : AlignedVisible107) :
    P20.Goal :=
  reduce201 (fun S l g t v nc two =>
    ⟨tw S l g t v nc two, nn S l g t v nc two, mn S l g t v nc two⟩) a

/-- **Single-cell (`SingleCell125`) reduction of `P20.Goal`**: consumes E124P (`noPaired124` /
    `singleCell124`) so `Twice201` reduces to `NoSingleCell201`. -/
theorem reduce201Cell (sc : NoSingleCell201) (nn : NN201) (mn : MN201) (a : AlignedVisible107) :
    P20.Goal :=
  reduce201Split (twiceOfNoSingleCell201 sc) nn mn a

/-- **`Cell88`-compatible reduction of `P20.Goal`**: directly accepts E123A's 9-field `Cell88`
    elimination (`NoCell88_201`), `NN201`, `MN201`, and `AlignedVisible107`. -/
theorem reduce201Cell88 (c88 : NoCell88_201) (nn : NN201) (mn : MN201) (a : AlignedVisible107) :
    P20.Goal :=
  reduce201Split (twiceOfCell88_201 c88) nn mn a

end
end P20.NS
