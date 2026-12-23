module

public import P20.SingleCell.Sound123

@[expose] public section

/-!
# E133S Bound133: E88 table checker with coefficient bounds (E131P chains)

The certificate of a selection is a chain (a `Tree` whose nodes mostly have one child) or, when the
bounds alone are contradictory, a positive cycle. Before the first node, the checker adds the
bound edges `boundEdges U c` computed from the support table and the selection (E131P
`e88_chain_ja.md` §1):

* A′ : a word of a row whose support lacks `a` or `x`: `[V]_x ≤ μ - 1`;
* X1 : a word of a row whose support does not contain `U(p+x) ∪ {a,x}`: `[V]_x ≤ μ`;
* PW1x : a one-letter word `ν x` outside row `(p,a)` (row with ≥ 2 supports): `ν ≥ μ + 1`;
* PW1 : a one-letter word `ν y` (`y ≠ x`) of a two-support row, and a one-letter word `ν' y` of
  another row with ≥ 2 supports: `ν' ≥ ν`.

Here `μ` is the variable of the word of row `(p,a)` (the first word, `[x]`). The soundness theorem
takes the validity of these edges as a hypothesis (`BoundSem`); it is proved for real
configurations in `BoundSem133`.
-/
namespace P20.Chk

def rowOf (w : Word) : Nat := (if w.side then 5 else 0) + w.inp

def muOf : List Word → Option Nat
  | ⟨false, 0, [(1, m)]⟩ :: _ => some m
  | _ => none

def needOK (U : Tab) (R : Row) : Bool :=
  [0, 1, 2, 3, 4].all fun e => !(bget (U.getD 1 []) e || e == 0 || e == 1) || bget R e

def edgesX (U : Tab) (m : Nat) (w : Word) : List Edge :=
  if rowOf w == 0 then [] else
    w.co.flatMap fun cv => if cv.1 == 1 then
      (if !(bget (U.getD (rowOf w) []) 0 && bget (U.getD (rowOf w) []) 1) then [⟨cv.2, m, 1⟩] else []) ++
      (if !needOK U (U.getD (rowOf w) []) then [⟨cv.2, m, 0⟩] else [])
    else []

def pureOf : Word → Option (Nat × Nat)
  | ⟨_, _, [cv]⟩ => some cv
  | _ => none

def edgesPx (U : Tab) (m : Nat) (w : Word) : List Edge :=
  match pureOf w with
  | some (c, v) => if rowOf w != 0 && c == 1 && decide (2 ≤ cntT (U.getD (rowOf w) [])) then [⟨m, v, 1⟩] else []
  | none => []

def edgesPP (U : Tab) (W : List Word) (w1 : Word) : List Edge :=
  match pureOf w1 with
  | some (c, v) =>
    if rowOf w1 != 0 && c != 1 && cntT (U.getD (rowOf w1) []) == 2 then
      W.flatMap fun w2 => match pureOf w2 with
        | some (c2, v2) => if c2 == c && rowOf w2 != rowOf w1 && rowOf w2 != 0 &&
            decide (2 ≤ cntT (U.getD (rowOf w2) [])) then [⟨v, v2, 0⟩] else []
        | none => []
    else []
  | none => []

def boundEdges (U : Tab) (c : List (List (List Nat))) : List Edge :=
  match muOf (wordsOf c) with
  | some m => (wordsOf c).flatMap fun w => edgesX U m w ++ edgesPx U m w ++ edgesPP U (wordsOf c) w
  | none => []

/-- A certificate: a selection, then a chain/tree, or (none) a positive cycle of the bound edges. -/
abbrev Cert133 := List (List (List Nat)) × Option Tree × List Nat

def certOK133 (U : Tab) (ct : Cert133) : Bool :=
  match ct.2.1 with
  | some t => checkT (wordsOf ct.1) (forbOf U) (lbEdges (wordsOf ct.1) ++ boundEdges U ct.1) t
  | none => cycOK (lbEdges (wordsOf ct.1) ++ boundEdges U ct.1) ct.2.2

def tableOK133 (U : Tab) (certs : List Cert133) (resid : List (List (List (List Nat)))) : Bool :=
  certs.all (certOK133 U) &&
  (selsOf U).all fun sel => !validSel sel || resid.contains sel || certs.any fun ct => covered ct.1 sel

variable (atom : Nat → Int)

/-- Validity of the bound edges for every real valuation of the words of a covered certificate. -/
def BoundSem (p q : Int) (U : Tab) (sel : List (List (List Nat))) : Prop :=
  ∀ c, covered c sel = true → ∀ val : Nat → Int, val 0 = 0 →
    (∀ w ∈ wordsOf c, wordOK atom val p q w ∧ ∀ x ∈ w.co, val x.2 ≥ lbOf w) →
    ∀ e ∈ boundEdges U c, edgeOK val e

/-- **Soundness of the chain checker.** -/
theorem tableOK133_sound (M : Int → Prop) (h0 : M 0) (hadd : ∀ a b, M a → M b → M (a + b))
    (p q : Int) (np : ¬ M p) (nq : ¬ M q) (nF : ¬ M (p + q))
    (hat : ∀ c, c < 5 → M (atom c))
    (U : Tab) (hU : TabForb atom M p q U)
    (certs : List Cert133) (resid : List (List (List (List Nat))))
    (hT : tableOK133 U certs resid = true)
    (sel : List (List (List Nat))) (hs : sel ∈ selsOf U) (hv : validSel sel = true)
    (hreal : ∀ r s, s ∈ sel.getD r [] →
      ∃ cs, RowWord atom p q r s cs ∧ (r = 0 → ∀ c ∈ cs, 2 ≤ c))
    (hb : BoundSem atom p q U sel) :
    sel ∈ resid := by
  simp only [tableOK133, Bool.and_eq_true, List.all_eq_true] at hT
  obtain ⟨hc, hsel⟩ := hT
  have := hsel sel hs
  simp only [hv, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.contains_iff_mem,
    List.any_eq_true] at this
  rcases this with h|⟨ct, hct, hcov⟩
  · exact h
  · exfalso
    have hck := hc ct hct
    obtain ⟨val, hsame, hge, hws⟩ := mkWords_lb atom p q (pairsFrom 0 ct.1) 0
      (fun v => if v = 0 then 0 else 1)
      (fun x hx => by
        obtain ⟨-, hm⟩ := pairsFrom_mem ct.1 0 x hx
        simp only [Nat.sub_zero] at hm
        exact hreal x.1 x.2 (covered_mem ct.1 sel hcov x.1 x.2 hm))
      (fun v hv => by simp only [if_neg (show v ≠ 0 by omega)]; omega)
    have hz : val 0 = 0 := by rw [hsame 0 (Nat.le_refl 0)]; simp
    have hv' : ∀ v, v ≠ 0 → val v ≥ 1 := fun v hv => hge v (by omega)
    have hw : ∀ i, i < (wordsOf ct.1).length → wordOK atom val p q ((wordsOf ct.1).getD i dw) :=
      fun i hi => (hws _ (getD_mem dw _ i hi)).1
    have hcs : ∀ e ∈ lbEdges (wordsOf ct.1) ++ boundEdges U ct.1, edgeOK val e := by
      intro e he
      rcases List.mem_append.mp he with he|he
      · exact lbEdges_sound val hz (wordsOf ct.1) (fun w hw => (hws w hw).2) e he
      · exact hb ct.1 hcov val hz hws e he
    unfold certOK133 at hck
    split at hck
    · rename_i t _
      exact checkT_sound (atom := atom) (val := val) (W := wordsOf ct.1) (forb := forbOf U)
        (M := M) (h0 := h0) (hadd := hadd) (p := p) (q := q) (np := np) (nq := nq) (nF := nF)
        (hforb := forbOf_sound atom M p q U hU) (hat := hat) (hw := hw) (hz := hz) (hv := hv')
        t _ hcs hck
    · exact cycOK_sound val _ hcs _ hck

end P20.Chk
