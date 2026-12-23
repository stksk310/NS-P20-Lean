module

public import P20.TwoColour.Chk128

@[expose] public section

/-!
# E128 Pair128: rows of two single-column colours (E89 non-midpoint pairs) and the chain format

`sel1`, `sel2` are E88 selections (ten cells, each a list of words, each a list of role letters
`a x i j k = 0 1 2 3 4`).  The second colour is renamed by `perm` (role `c` is the actual atom
`perm[c]`).  Rows are listed as in `E89/checks/independent.py` (`setup`).
-/
namespace P20.Chk

/-- Formal values of the four layers `p, q = F - p, r, s = F - r` in coordinates `(F, p, r)`. -/
def lay : Nat → V3
  | 0 => ⟨0, 1, 0⟩
  | 1 => ⟨1, -1, 0⟩
  | 2 => ⟨0, 0, 1⟩
  | _ => ⟨1, 0, -1⟩

def T89 : List V3 := [lay 0, lay 1, lay 2, lay 3, ⟨1, 0, 0⟩]

/-- A raw row: layer, input atom, letters (actual atoms). -/
abbrev Raw := Nat × Nat × List Nat

def idxOf (perm : List Nat) (h : Nat) : Nat := perm.idxOf h

def cellRows (layer h : Nat) (cell : List (List Nat)) (conv : Nat → Nat) : List Raw :=
  cell.map fun w => (layer, h, w.map conv)

def colourRows (sel : List (List (List Nat))) (perm : List Nat) (l0 : Nat) : List Raw :=
  ([0, 1, 2, 3, 4].flatMap fun h => cellRows l0 h (sel.getD (idxOf perm h) []) (perm.getD · 0)) ++
  ([0, 1, 2, 3, 4].flatMap fun h => cellRows (l0 + 1) h (sel.getD (5 + idxOf perm h) []) (perm.getD · 0))

def idP : List Nat := [0, 1, 2, 3, 4]

def rows89 (sel1 sel2 : List (List (List Nat))) (perm : List Nat) : List Raw :=
  colourRows sel1 idP 0 ++ colourRows sel2 perm 2

def var8 (r a : Nat) : Nat := 5 * r + a + 1

def mkWFrom : Nat → List Raw → List Word8
  | _, [] => []
  | r, x :: rest => ⟨lay x.1, x.2.1, x.2.2.map fun a => (a, var8 r a)⟩ :: mkWFrom (r + 1) rest

def mkW8 (rows : List Raw) : List Word8 := mkWFrom 0 rows

/-- Full supports of the ten cells of a colour, indexed by `tier * 5 + h` (actual input `h`). -/
def dedupN : List Nat → List Nat
  | [] => []
  | a :: r => if r.contains a then dedupN r else a :: dedupN r

def fullCells (sel : List (List (List Nat))) (perm : List Nat) : List (List Nat) :=
  [0, 5].flatMap fun t => [0, 1, 2, 3, 4].map fun h =>
    dedupN (((sel.getD (t + idxOf perm h) []).flatten).map (perm.getD · 0))

/-- Full supports of the twenty cells, indexed by `layer * 5 + h`. -/
def fulls89 (sel1 sel2 : List (List (List Nat))) (perm : List Nat) : List (List Nat) :=
  fullCells sel1 idP ++ fullCells sel2 perm

/-- First row index of the cell `(layer, h)`. -/
def firstRow (rows : List Raw) (layer h : Nat) : Nat :=
  rows.findIdx fun x => x.1 == layer && x.2.1 == h

/-- The two pure columns: `(axis, pure row, pure input)`. -/
def betas (rows : List Raw) (perm : List Nat) : List (Nat × Nat × Nat) :=
  [(1, firstRow rows 0 0, 0), (perm.getD 1 0, firstRow rows 2 (perm.getD 0 0), perm.getD 0 0)]

def rowEdges (fu : List (List Nat)) (bs : List (Nat × Nat × Nat)) (r : Nat) (x : Raw) : List Edge :=
  let f := fu.getD (5 * x.1 + x.2.1) []
  x.2.2.flatMap fun a =>
    ⟨0, var8 r a, if x.2.2.length == 1 then 2 else 1⟩ ::
    ((bs.filter fun b => b.1 == a && f.length == 2).map fun b =>
      ⟨var8 r a, var8 b.2.1 a, if f.contains b.2.2 then 0 else 1⟩)

def edgesFrom (fu : List (List Nat)) (bs : List (Nat × Nat × Nat)) : Nat → List Raw → List Edge
  | _, [] => []
  | r, x :: rest => rowEdges fu bs r x ++ edgesFrom fu bs (r + 1) rest

def initE (rows : List Raw) (fu : List (List Nat)) (perm : List Nat) : List Edge :=
  edgesFrom fu (betas rows perm) 0 rows

def forb89 (fu : List (List Nat)) : List (V3 × Nat × Nat) :=
  [0, 1, 2, 3].flatMap fun l => [0, 1, 2, 3, 4].flatMap fun h =>
    ([0, 1, 2, 3, 4].filter fun b => !(fu.getD (5 * l + h) []).contains b).map fun b => (lay l, h, b)

/-- One step of a chain: negative row, positive rows, adjustment, the surviving axis, cycles. -/
structure Step where
  neg : Nat
  pos : List Nat
  adj : Option (Nat × Nat)
  kid : Nat
  cyc : List (Nat × List Nat)

def mkTree : List Step → Tree
  | [] => .node none [] none [] []
  | [s] => .node (some s.neg) s.pos s.adj [] s.cyc
  | s :: r => .node (some s.neg) s.pos s.adj [(s.kid, mkTree r)] s.cyc

/-- Initial edges grouped by axis (the axis of the destination variable). -/
def byAxis (es : List Edge) : List (List Edge) :=
  [0, 1, 2, 3, 4].map fun a => es.filter fun e => (e.dst + 4) % 5 == a

def pairCore (rows : List Raw) (fu : List (List Nat)) (perm : List Nat) (ch : List Step) : Bool :=
  checkA (mkW8 rows) T89 (forb89 fu) (byAxis (initE rows fu perm)) (mkTree ch)

def pairOK (sel1 sel2 : List (List (List Nat))) (perm : List Nat) (ch : List Step) : Bool :=
  pairCore (rows89 sel1 sel2 perm) (fulls89 sel1 sel2 perm) perm ch

end P20.Chk

namespace P20.Chk

/-- Inverse renaming: `invP perm` sends an actual atom `c` to its role `perm.idxOf c`. -/
def invP (perm : List Nat) : List Nat := [0, 1, 2, 3, 4].map fun c => perm.idxOf c

/-- The only configuration E89 leaves to E120-BB: both colours on selection 14, renaming `xaikj`. -/
def exclBB (u v : Nat) (perm : List Nat) : Bool := u == 14 && v == 14 && perm == [1, 0, 2, 4, 3]

/-- Every certificate of a part checks. -/
def partOK (sel : List (List (List (List Nat)))) (u v : Nat) (data : List (List Nat × List Step)) : Bool :=
  data.all (fun c => pairOK (sel.getD u []) (sel.getD v []) c.1 c.2)

/-- The renamings in `ps` cover `all` (except the E120-BB configuration). -/
def coverOK (all : List (List Nat)) (u v : Nat) (ps : List (List Nat)) : Bool :=
  all.all (fun perm => exclBB u v perm || ps.contains perm)

theorem chunk_sound (sel : List (List (List (List Nat)))) (all : List (List Nat)) (u v : Nat)
    (data : List (List Nat × List Step)) (h1 : partOK sel u v data = true)
    (h2 : coverOK all u v (data.map (·.1)) = true)
    (perm : List Nat) (hp : perm ∈ all) (hx : exclBB u v perm = false) :
    ∃ ch, pairOK (sel.getD u []) (sel.getD v []) perm ch = true := by
  unfold partOK at h1
  unfold coverOK at h2
  simp only [List.all_eq_true] at h1 h2
  have h3 := h2 perm hp
  simp only [hx, Bool.false_or, List.contains_iff_mem, List.mem_map] at h3
  obtain ⟨c, hc, rfl⟩ := h3
  exact ⟨c.2, h1 c hc⟩

theorem partOK_append (sel : List (List (List (List Nat)))) (u v : Nat)
    (a b : List (List Nat × List Step)) (ha : partOK sel u v a = true) (hb : partOK sel u v b = true) :
    partOK sel u v (a ++ b) = true := by
  unfold partOK at *; rw [List.all_append, ha, hb]; rfl

end P20.Chk
