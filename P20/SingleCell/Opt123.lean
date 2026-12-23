module

public import P20.SingleCell.Tab123

@[expose] public section

/-! Word families of a support table, the selection checker, and its soundness. -/
namespace P20.Chk

def suppFrom : Nat → Row → List Nat
  | _, [] => []
  | c, b :: v => if b then c :: suppFrom (c + 1) v else suppFrom (c + 1) v

def supp (v : Row) : List Nat := suppFrom 0 v

/-- Admissible word families for a row with support `s` (E88 §2). -/
def options : List Nat → List (List (List Nat))
  | [y] => [[[y]]]
  | [y, z] => if y == 1 || z == 1 then [[[y, z]]] else [[[y, z]], [[y], [z]]]
  | [y, z, w] => [[[y, z, w]], [[y, z], [y, w]], [[y, z], [z, w]], [[y, w], [z, w]],
      [[y, z], [w]], [[y, w], [z]], [[z, w], [y]], [[y], [z], [w]]]
  | _ => []

def prod : List (List (List (List Nat))) → List (List (List (List Nat)))
  | [] => [[]]
  | o :: os => o.flatMap fun f => (prod os).map fun rest => f :: rest

def selsOf (U : Tab) : List (List (List (List Nat))) := prod (U.map (fun v => options (supp v)))

def isDP : List (List Nat) → Bool
  | [[_], [_]] => true
  | _ => false

def letters (f : List (List Nat)) : List Nat := f.flatten

/-- Two double-pure rows sharing a letter must lie in opposite layers with different inputs. -/
def dpPairOK (r1 : Nat) (f1 : List (List Nat)) (r2 : Nat) (f2 : List (List Nat)) : Bool :=
  r1 == r2 || !isDP f1 || !isDP f2 || !(letters f1).any (fun y => (letters f2).contains y) ||
  (decide (r1 < 5) != decide (r2 < 5) && r1 % 5 != r2 % 5 && letters f1 == letters f2)

def idx10 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

def validSel (sel : List (List (List Nat))) : Bool :=
  idx10.all fun r1 => idx10.all fun r2 => dpPairOK r1 (sel.getD r1 []) r2 (sel.getD r2 [])

def pairsFrom : Nat → List (List (List Nat)) → List (Nat × List Nat)
  | _, [] => []
  | r, f :: rest => f.map (fun s => (r, s)) ++ pairsFrom (r + 1) rest

def wordsOf (sel : List (List (List Nat))) : List Word := mkWordsFrom 0 (pairsFrom 0 sel)
def nvars (sel : List (List (List Nat))) : Nat := ((pairsFrom 0 sel).map (·.2.length)).sum

/-- Lower bound of the coefficients of a word: 2 in the row `p + a`, otherwise 1. -/
def lbOf (w : Word) : Int := if !w.side && w.inp == 0 then 2 else 1

def lbEdges (W : List Word) : List Edge :=
  W.flatMap fun w => w.co.map fun x => ⟨0, x.2, lbOf w⟩

def forbOf (U : Tab) : List (Bool × Nat × Nat) :=
  [false, true].flatMap fun s => [0, 1, 2, 3, 4].flatMap fun t => ([0, 1, 2, 3, 4].filter
    (fun u => !bget (U.getD ((if s then 5 else 0) + t) []) u)).map fun u => (s, t, u)

def covered (c sel : List (List (List Nat))) : Bool :=
  decide (c.length ≤ 10) && idx10.all fun r => (c.getD r []).all fun s => (sel.getD r []).contains s

def certsOK (U : Tab) (certs : List (List (List (List Nat)) × Tree)) : Bool :=
  certs.all fun ct => checkT (wordsOf ct.1) (forbOf U) (lbEdges (wordsOf ct.1)) ct.2

def tableOK (U : Tab) (certs : List (List (List (List Nat)) × Tree))
    (resid : List (List (List (List Nat)))) : Bool :=
  certsOK U certs &&
  (selsOf U).all fun sel => !validSel sel || resid.contains sel || certs.any fun ct => covered ct.1 sel

end P20.Chk
