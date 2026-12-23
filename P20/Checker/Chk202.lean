module


@[expose] public section

/-!
# E202N Chk202: Pure-`Nat` Linear-Time Witness-Driven Reflective Checker

Pure Lean 4.19.0 (zero external imports, standard 3 axioms only, pure kernel `rfl` replay).
Key engineering properties for Lean 4.19.0 kernel (`rfl`) speed:
1. 100% pure-`Nat` arithmetic (`OFF = 64`) in the executable checker (native GMP primitives).
2. **Thunk-free edge updates**: every derived edge carries its literal `(u, v, w)` in the witness;
   validation (`checkImpose` / `checkSignedAdd` / `checkZeroAdds`) returns `Bool` and is
   completely decoupled via `&&` from updating `edges` with the literal edges, eliminating
   call-by-name exponential re-evaluation across multi-step traces.
3. Full `Int`-valued soundness proved in `checkTrace_sound`.
-/

namespace P20.Chk202

/-- Global offset for signed integers stored as `Nat`: value `n` represents `(n : Int) - 64`. -/
def OFF : Nat := 64

/-- Five-slot fixed container indexed by `0..4` (`a, x, i, j, k`). -/
structure Vec5 (α : Type) where
  a : α
  x : α
  i : α
  j : α
  k : α
  deriving Repr, DecidableEq

def Vec5.get {α : Type} (v : Vec5 α) : Nat → α
  | 0 => v.a
  | 1 => v.x
  | 2 => v.i
  | 3 => v.j
  | _ => v.k

def Vec5.set {α : Type} (v : Vec5 α) (z : Nat) (val : α) : Vec5 α :=
  match z with
  | 0 => { v with a := val }
  | 1 => { v with x := val }
  | 2 => { v with i := val }
  | 3 => { v with j := val }
  | _ => { v with k := val }

def Vec5.all {α : Type} (v : Vec5 α) (f : Nat → α → Bool) : Bool :=
  f 0 v.a && f 1 v.x && f 2 v.i && f 3 v.j && f 4 v.k

/-- Direct list indexing without `GetElem?` typeclass overhead. -/
def getAt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => getAt xs n

def getAtD {α : Type} (xs : List α) (n : Nat) (d : α) : α :=
  match getAt xs n with
  | some x => x
  | none => d

/-- Test whether atom `z` (`0..4`) is set in 5-bit mask `m`. -/
def hasBit (m : Nat) : Nat → Bool
  | 0 => Nat.beq (Nat.mod m 2) 1
  | 1 => Nat.beq (Nat.mod (Nat.div m 2) 2) 1
  | 2 => Nat.beq (Nat.mod (Nat.div m 4) 2) 1
  | 3 => Nat.beq (Nat.mod (Nat.div m 8) 2) 1
  | 4 => Nat.beq (Nat.mod (Nat.div m 16) 2) 1
  | _ => false

/-- Difference constraint `val z u - val z v ≥ (w : Int) - 64`. -/
structure Edge where
  u : Nat
  v : Nat
  w : Nat
  deriving Repr, DecidableEq

/-- Symbolic layer specification (all signed coords shifted by `+64`). -/
structure LayerSpec where
  pf0 : Nat
  pf1 : Nat
  pf2 : Nat
  d0  : Nat
  d2  : Nat
  deriving Repr, DecidableEq

/-- Word/row specification. -/
structure RowSpec where
  layer : Nat
  inp   : Nat
  vars  : Vec5 Nat
  deriving Repr, DecidableEq

/-- Case configuration shared across all steps of a trace (`fVec` shifted by `+64`). -/
structure CaseCfg where
  layers : List LayerSpec
  fVec   : Nat × Nat × Nat
  hiMask : List Nat
  rows   : List RowSpec
  deriving Repr, DecidableEq

/-- Witness proving `c + ∑ val(pos[i]) - ∑ val(neg[i]) ≥ d`. -/
structure SumWit where
  perm  : List Nat
  paths : List (List Nat)
  deriving Repr, DecidableEq

/-- Strict-sign witness on one axis (`isPos = true`: `D_z ≥ 1`; `false`: `-D_z ≥ 1`). -/
structure StrictWit where
  z     : Nat
  isPos : Bool
  wit   : SumWit
  deriving Repr, DecidableEq

/-- Zero-forcing certificate for `E102-C`. -/
inductive ZeroCert where
  | noNeg     (wits : Vec5 SumWit)
  | noPos     (wits : Vec5 SumWit)
  | oneNegNoB (zN : Nat) (wits : Vec5 SumWit) (bWit : SumWit)
  deriving Repr, DecidableEq

/-- One derived residual edge from `c + ∑ pos - ∑ neg ≤ 0`, carrying its literal edge `(u, v, w)`. -/
structure ResEdge where
  i     : Nat
  j     : Nat
  u     : Nat
  v     : Nat
  w     : Nat
  perm  : List Nat
  paths : List (List Nat)
  deriving Repr, DecidableEq

/-- One derived edge from `signedAdd`, carrying its literal target and offset weight. -/
structure SignedEdge where
  skip   : Option Nat
  target : Nat
  w      : Nat
  paths  : List (List Nat)
  deriving Repr, DecidableEq

/-- Payload of a `cancel` step (`E102-C`). -/
inductive CancelMode where
  | zeroEnd (st : StrictWit) (zc : ZeroCert)
  | zeroAdd (zc : ZeroCert) (adds : List (Nat × Bool × List ResEdge))
  | oneNeg  (st : StrictWit) (zN : Nat) (elim : Vec5 SumWit) (der : List ResEdge)
  | twoNeg  (st : StrictWit) (z1 z2 : Nat) (elim : Vec5 SumWit) (bWit : SumWit) (der : List ResEdge)
  deriving Repr, DecidableEq

/-- One step in a witness-driven refutation trace. -/
inductive Step where
  | cycle     (z start : Nat) (path : List Nat)
  | signedEnd (neg : Nat) (pos : List Nat) (adj : Option (Nat × Nat × Nat)) (wits : Vec5 SumWit)
  | signedAdd (neg : Nat) (pos : List Nat) (adj : Option (Nat × Nat × Nat))
              (zStar : Nat) (vVar : Nat) (elim : Vec5 SumWit) (added : List SignedEdge)
  | cancel    (pos neg : List Nat) (mode : CancelMode)
  deriving Repr, DecidableEq

/-! ## Pure-`Nat` Thunk-Free Executable Checker -/

def ZERO : Nat := 0
def BETA : Nat := 1

def walkPath (es : List Edge) (cur acc cnt : Nat) : List Nat → Option (Nat × Nat × Nat)
  | [] => some (cur, acc, cnt)
  | ei :: rest =>
    match getAt es ei with
    | some e =>
      if Nat.beq e.u cur then
        walkPath es e.v (Nat.add acc e.w) (Nat.add cnt 1) rest
      else none
    | none => none

def checkPath (es : List Edge) (u v dOff : Nat) (path : List Nat) : Bool :=
  match walkPath es u OFF 0 path with
  | some (cur, acc, cnt) =>
    Nat.beq cur v && Nat.ble (Nat.add dOff (Nat.mul OFF cnt)) acc
  | none => false

def padZero (xs : List Nat) (n : Nat) : List Nat :=
  xs ++ List.replicate (Nat.sub n xs.length) ZERO

def isPerm (n : Nat) (perm : List Nat) : Bool :=
  match perm with
  | [] => Nat.beq n 0
  | [a] => Nat.beq n 1 && Nat.beq a 0
  | [a, b] => Nat.beq n 2 &&
      ((Nat.beq a 0 && Nat.beq b 1) || (Nat.beq a 1 && Nat.beq b 0))
  | [a, b, c] => Nat.beq n 3 &&
      ((Nat.beq a 0 && ((Nat.beq b 1 && Nat.beq c 2) || (Nat.beq b 2 && Nat.beq c 1))) ||
       (Nat.beq a 1 && ((Nat.beq b 0 && Nat.beq c 2) || (Nat.beq b 2 && Nat.beq c 0))) ||
       (Nat.beq a 2 && ((Nat.beq b 0 && Nat.beq c 1) || (Nat.beq b 1 && Nat.beq c 0))))
  | _ => Nat.beq perm.length n && (List.range n).all (fun k => perm.contains k)

def sumPaths (es : List Edge) (neg : List Nat) :
    List Nat → List Nat → List (List Nat) → Nat → Nat → Option (Nat × Nat)
  | [], [], [], acc, cnt => some (acc, cnt)
  | u :: us, pi :: ps, path :: paths, acc, cnt =>
    match getAt neg pi with
    | some v =>
      match walkPath es u acc cnt path with
      | some (cur, acc', cnt') =>
        if Nat.beq cur v then sumPaths es neg us ps paths acc' cnt' else none
      | none => none
    | none => none
  | _, _, _, _, _ => none

def walk2 (es : List Edge) (cP cN dOff u0 v0 u1 v1 : Nat) (p0 p1 : List Nat) : Bool :=
  match walkPath es u0 (Nat.add OFF cP) 0 p0 with
  | some (c0, a0, k0) =>
    if Nat.beq c0 v0 then
      match walkPath es u1 a0 k0 p1 with
      | some (c1, a1, k1) =>
        Nat.beq c1 v1 && Nat.ble (Nat.add (Nat.add dOff cN) (Nat.mul OFF k1)) a1
      | none => false
    else false
  | none => false

def walk3 (es : List Edge) (cP cN dOff u0 v0 u1 v1 u2 v2 : Nat) (p0 p1 p2 : List Nat) : Bool :=
  match walkPath es u0 (Nat.add OFF cP) 0 p0 with
  | some (c0, a0, k0) =>
    if Nat.beq c0 v0 then
      match walkPath es u1 a0 k0 p1 with
      | some (c1, a1, k1) =>
        if Nat.beq c1 v1 then
          match walkPath es u2 a1 k1 p2 with
          | some (c2, a2, k2) =>
            Nat.beq c2 v2 && Nat.ble (Nat.add (Nat.add dOff cN) (Nat.mul OFF k2)) a2
          | none => false
        else false
      | none => false
    else false
  | none => false

def walk3Perm (es : List Edge) (cP cN dOff u0 u1 u2 v0 v1 v2 : Nat)
    (perm : List Nat) (p0 p1 p2 : List Nat) : Bool :=
  match perm with
  | [0, 1, 2] => walk3 es cP cN dOff u0 v0 u1 v1 u2 v2 p0 p1 p2
  | [0, 2, 1] => walk3 es cP cN dOff u0 v0 u1 v2 u2 v1 p0 p1 p2
  | [1, 0, 2] => walk3 es cP cN dOff u0 v1 u1 v0 u2 v2 p0 p1 p2
  | [1, 2, 0] => walk3 es cP cN dOff u0 v1 u1 v2 u2 v0 p0 p1 p2
  | [2, 0, 1] => walk3 es cP cN dOff u0 v2 u1 v0 u2 v1 p0 p1 p2
  | [2, 1, 0] => walk3 es cP cN dOff u0 v2 u1 v1 u2 v0 p0 p1 p2
  | _ => false

def checkSumGeGen (es : List Edge) (cP cN : Nat) (pos neg : List Nat) (dOff : Nat)
    (wit : SumWit) : Bool :=
  let n := if Nat.ble pos.length neg.length then neg.length else pos.length
  let pl := padZero pos n
  let mn := padZero neg n
  if isPerm n wit.perm then
    match sumPaths es mn pl wit.perm wit.paths (Nat.add OFF cP) 0 with
    | some (acc, cnt) => Nat.ble (Nat.add (Nat.add dOff cN) (Nat.mul OFF cnt)) acc
    | none => false
  else false

def checkSumGe (es : List Edge) (cP cN : Nat) (pos neg : List Nat) (dOff : Nat)
    (wit : SumWit) : Bool :=
  match pos, neg, wit.perm, wit.paths with
  | [u0, u1], [v0, v1], [0, 1], [p0, p1] => walk2 es cP cN dOff u0 v0 u1 v1 p0 p1
  | [u0, u1], [v0, v1], [1, 0], [p0, p1] => walk2 es cP cN dOff u0 v1 u1 v0 p0 p1
  | [u0, u1], [v0], [0, 1], [p0, p1] => walk2 es cP cN dOff u0 v0 u1 ZERO p0 p1
  | [u0, u1], [v0], [1, 0], [p0, p1] => walk2 es cP cN dOff u0 ZERO u1 v0 p0 p1
  | [u0, u1, u2], [v0, v1], perm, [p0, p1, p2] => walk3Perm es cP cN dOff u0 u1 u2 v0 v1 ZERO perm p0 p1 p2
  | [u0, u1, u2], [v0], perm, [p0, p1, p2] => walk3Perm es cP cN dOff u0 u1 u2 v0 ZERO ZERO perm p0 p1 p2
  | _, _, _, _ => checkSumGeGen es cP cN pos neg dOff wit

def dropAt {α : Type} : Nat → List α → List α
  | _, [] => []
  | 0, _ :: xs => xs
  | k + 1, x :: xs => x :: dropAt k xs

/-- Literal edges produced by a `List ResEdge` (completely independent of validation). -/
def resEdges (res : List ResEdge) : List Edge :=
  res.map (fun re => ⟨re.u, re.v, re.w⟩)

/-- Thunk-free validation of a list of residual edges (returns `Bool` only). -/
def checkImpose (es : List Edge) (cP cN : Nat) (pos neg : List Nat) : List ResEdge → Bool
  | [] => true
  | re :: rest =>
    let n0 := if Nat.ble pos.length neg.length then neg.length else pos.length
    let n := if Nat.ble n0 1 then 1 else n0
    let pl := padZero pos n
    let mn := padZero neg n
    let ok :=
      match getAt pl re.i, getAt mn re.j with
      | some a, some b =>
        Nat.beq b re.u && Nat.beq a re.v &&
        let remP := dropAt re.i pl
        let remM := dropAt re.j mn
        if isPerm remP.length re.perm then
          match sumPaths es remM remP re.perm re.paths (Nat.add OFF cP) 0 with
          | some (acc, cnt) =>
            Nat.ble (Nat.add (Nat.add re.w cN) (Nat.mul OFF cnt)) acc
          | none => false
        else false
      | _, _ => false
    ok && checkImpose (es ++ [⟨re.u, re.v, re.w⟩]) cP cN pos neg rest

def sumPF (cfg : CaseCfg) : List Nat → Option (Nat × Nat × Nat × Nat)
  | [] => some (0, 0, 0, 0)
  | r :: rs =>
    match getAt cfg.rows r with
    | some row =>
      match getAt cfg.layers row.layer, sumPF cfg rs with
      | some L, some (a, b, c, k) =>
        some (Nat.add L.pf0 a, Nat.add L.pf1 b, Nat.add L.pf2 c, Nat.add 1 k)
      | _, _ => none
    | none => none

def eqDiffPF (p0 p1 p2 kp n0 n1 n2 kn g0 g1 g2 : Nat) : Bool :=
  let lhsK := Nat.mul OFF (Nat.add kn 1)
  let rhsK := Nat.mul OFF kp
  Nat.beq (Nat.add p0 lhsK) (Nat.add (Nat.add n0 g0) rhsK) &&
  Nat.beq (Nat.add p1 lhsK) (Nat.add (Nat.add n1 g1) rhsK) &&
  Nat.beq (Nat.add p2 lhsK) (Nat.add (Nat.add n2 g2) rhsK)

def eqSamePF (p0 p1 p2 kp n0 n1 n2 kn : Nat) : Bool :=
  let kN := Nat.mul OFF kn
  let kP := Nat.mul OFF kp
  Nat.beq (Nat.add p0 kN) (Nat.add n0 kP) &&
  Nat.beq (Nat.add p1 kN) (Nat.add n1 kP) &&
  Nat.beq (Nat.add p2 kN) (Nat.add n2 kP)

def rowConstPN (cfg : CaseCfg) (r z : Nat) : Nat × Nat :=
  match getAt cfg.rows r with
  | some row =>
    let inpN := if Nat.beq z row.inp then 1 else 0
    match getAt cfg.layers row.layer with
    | some L =>
      if Nat.beq z 0 then (OFF, Nat.add inpN L.d0)
      else if Nat.beq z 2 then (OFF, Nat.add inpN L.d2)
      else (0, inpN)
    | none => (0, inpN)
  | none => (0, 0)

def sumRowConstPN (cfg : CaseCfg) (z : Nat) : List Nat → Nat × Nat
  | [] => (0, 0)
  | r :: rs =>
    let (p1, n1) := rowConstPN cfg r z
    let (p2, n2) := sumRowConstPN cfg z rs
    (Nat.add p1 p2, Nat.add n1 n2)

def adjConstPN (cfg : CaseCfg) (adj : Option (Nat × Nat × Nat)) (z : Nat) : Nat × Nat :=
  match adj with
  | none => (0, 0)
  | some (h, zForb, t) =>
    let hP := if Nat.beq z h then 1 else 0
    let zN := if Nat.beq z zForb then 1 else 0
    match getAt cfg.layers t with
    | some L =>
      if Nat.beq z 0 then (Nat.add L.d0 hP, Nat.add OFF zN)
      else if Nat.beq z 2 then (Nat.add L.d2 hP, Nat.add OFF zN)
      else (hP, zN)
    | none => (hP, zN)

def exprConstPN (cfg : CaseCfg) (pos neg : List Nat) (adj : Option (Nat × Nat × Nat))
    (z : Nat) : Nat × Nat :=
  let (pp, pn) := sumRowConstPN cfg z pos
  let (np, nn) := sumRowConstPN cfg z neg
  let (ap, an) := adjConstPN cfg adj z
  (Nat.add (Nat.add pp nn) ap, Nat.add (Nat.add pn np) an)

def rowVars (cfg : CaseCfg) (rs : List Nat) (z : Nat) : List Nat :=
  rs.map (fun r => match getAt cfg.rows r with | some row => row.vars.get z | none => ZERO)

def validOutside (cfg : CaseCfg) (neg : Nat) (pos : List Nat)
    (adj : Option (Nat × Nat × Nat)) : Bool :=
  match sumPF cfg pos, sumPF cfg [neg] with
  | some (p0, p1, p2, kp), some (n0, n1, n2, kn) =>
    match adj with
    | none =>
      eqDiffPF p0 p1 p2 kp n0 n1 n2 kn cfg.fVec.1 cfg.fVec.2.1 cfg.fVec.2.2 ||
      cfg.layers.any (fun L =>
        eqDiffPF p0 p1 p2 kp n0 n1 n2 kn L.pf0 L.pf1 L.pf2 &&
        Nat.beq L.d0 OFF && Nat.beq L.d2 OFF)
    | some (h, zForb, t) =>
      match getAt cfg.layers t with
      | some L =>
        Nat.ble h 4 && Nat.ble zForb 4 && !(Nat.beq h zForb) &&
        eqDiffPF p0 p1 p2 kp n0 n1 n2 kn L.pf0 L.pf1 L.pf2 &&
        !(hasBit (getAtD cfg.hiMask (Nat.add (Nat.mul 5 t) h) 31) zForb)
      | none => false
  | _, _ => false

def validZero (cfg : CaseCfg) (pos neg : List Nat) : Bool :=
  match sumPF cfg pos, sumPF cfg neg with
  | some (p0, p1, p2, kp), some (n0, n1, n2, kn) =>
    eqSamePF p0 p1 p2 kp n0 n1 n2 kn
  | _, _ => false

def sumLowerSkip (es : List Edge) (skip : Option Nat) (idx : Nat) :
    List Nat → List (List Nat) → Nat → Nat → Option (Nat × Nat)
  | [], [], acc, cnt => some (acc, cnt)
  | u :: us, paths, acc, cnt =>
    if (match skip with | some k => Nat.beq k idx | none => false) then
      sumLowerSkip es skip (Nat.add idx 1) us paths acc cnt
    else
      match paths with
      | p :: ps =>
        match walkPath es u acc cnt p with
        | some (cur, acc', cnt') =>
          if Nat.beq cur ZERO then
            sumLowerSkip es skip (Nat.add idx 1) us ps acc' cnt'
          else none
        | none => none
      | [] => none
  | [], _ :: _, _, _ => none

/-- Literal edges produced by a `List SignedEdge`. -/
def signedEdges (v : Nat) (added : List SignedEdge) : List Edge :=
  added.map (fun se => ⟨v, se.target, se.w⟩)

/-- Thunk-free validation of a list of `SignedEdge`s. -/
def checkSignedAdd (es : List Edge) (cP cN : Nat) (u : List Nat) (v : Nat) :
    List SignedEdge → Bool
  | [] => true
  | se :: rest =>
    let okTarget :=
      match se.skip with
      | none => Nat.beq se.target ZERO
      | some k =>
        match getAt u k with
        | some t => Nat.beq se.target t
        | none => false
    let ok :=
      okTarget &&
      match sumLowerSkip es se.skip 0 u se.paths (Nat.add (Nat.add OFF 1) cP) 0 with
      | some (acc, cnt) => Nat.ble (Nat.add (Nat.add se.w cN) (Nat.mul OFF cnt)) acc
      | none => false
    ok && checkSignedAdd (es ++ [⟨v, se.target, se.w⟩]) cP cN u v rest

def checkStrict (cfg : CaseCfg) (edges : Vec5 (List Edge)) (pos neg : List Nat)
    (st : StrictWit) : Bool :=
  Nat.ble st.z 4 &&
  let u := rowVars cfg pos st.z
  let v := rowVars cfg neg st.z
  let (cP, cN) := exprConstPN cfg pos neg none st.z
  if st.isPos then
    checkSumGe (edges.get st.z) cP cN u v (Nat.add OFF 1) st.wit
  else
    checkSumGe (edges.get st.z) cN cP v u (Nat.add OFF 1) st.wit

def checkZeroCert (cfg : CaseCfg) (edges : Vec5 (List Edge)) (pos neg : List Nat) :
    ZeroCert → Bool
  | .noNeg wits =>
    wits.all (fun z w =>
      let (cP, cN) := exprConstPN cfg pos neg none z
      checkSumGe (edges.get z) cP cN (rowVars cfg pos z) (rowVars cfg neg z) OFF w)
  | .noPos wits =>
    wits.all (fun z w =>
      let (cP, cN) := exprConstPN cfg pos neg none z
      checkSumGe (edges.get z) cN cP (rowVars cfg neg z) (rowVars cfg pos z) OFF w)
  | .oneNegNoB zN wits bWit =>
    Nat.ble zN 4 &&
    wits.all (fun z w =>
      let (cP, cN) := exprConstPN cfg pos neg none z
      if Nat.beq z zN then
        checkSumGe (edges.get z) cP cN (rowVars cfg pos z ++ [BETA]) (rowVars cfg neg z) OFF bWit
      else
        checkSumGe (edges.get z) cP cN (rowVars cfg pos z) (rowVars cfg neg z) OFF w)

/-- Update `edges` with literal edges from `adds` (independent of validation). -/
def addZeroEdges (edges : Vec5 (List Edge)) :
    List (Nat × Bool × List ResEdge) → Vec5 (List Edge)
  | [] => edges
  | (z, _, der) :: rest =>
    addZeroEdges (edges.set z (edges.get z ++ resEdges der)) rest

/-- Thunk-free validation of `zeroAdd` list. -/
def checkZeroAdds (cfg : CaseCfg) (pos neg : List Nat) (edges : Vec5 (List Edge)) :
    List (Nat × Bool × List ResEdge) → Bool
  | [] => true
  | (z, isNeg, der) :: rest =>
    Nat.ble z 4 &&
    (let u := rowVars cfg pos z
     let v := rowVars cfg neg z
     let (cP, cN) := exprConstPN cfg pos neg none z
     if !isNeg then checkImpose (edges.get z) cP cN u v der
     else checkImpose (edges.get z) cN cP v u der) &&
    checkZeroAdds cfg pos neg (edges.set z (edges.get z ++ resEdges der)) rest

/-- Run a complete refutation trace in strict linear kernel time (zero thunks). -/
def checkTrace (cfg : CaseCfg) (edges : Vec5 (List Edge)) : List Step → Bool
  | [] => false
  | step :: rest =>
    match step with
    | .cycle z start path =>
      Nat.ble z 4 && checkPath (edges.get z) start start (Nat.add OFF 1) path
    | .signedEnd neg pos adj wits =>
      validOutside cfg neg pos adj &&
      wits.all (fun z w =>
        let (cP, cN) := exprConstPN cfg pos [neg] adj z
        checkSumGe (edges.get z) cP cN (rowVars cfg pos z) (rowVars cfg [neg] z) OFF w)
    | .signedAdd neg pos adj zStar vVar elim added =>
      validOutside cfg neg pos adj && Nat.ble zStar 4 &&
      Nat.beq vVar (match getAt cfg.rows neg with | some r => r.vars.get zStar | none => ZERO) &&
      elim.all (fun z w =>
        if Nat.beq z zStar then true
        else
          let (cP, cN) := exprConstPN cfg pos [neg] adj z
          checkSumGe (edges.get z) cP cN (rowVars cfg pos z) (rowVars cfg [neg] z) OFF w) &&
      (let (cP, cN) := exprConstPN cfg pos [neg] adj zStar
       checkSignedAdd (edges.get zStar) cP cN (rowVars cfg pos zStar) vVar added) &&
      checkTrace cfg (edges.set zStar (edges.get zStar ++ signedEdges vVar added)) rest
    | .cancel pos neg mode =>
      validZero cfg pos neg &&
      match mode with
      | .zeroEnd st zc =>
        checkStrict cfg edges pos neg st && checkZeroCert cfg edges pos neg zc
      | .zeroAdd zc adds =>
        checkZeroCert cfg edges pos neg zc &&
        checkZeroAdds cfg pos neg edges adds &&
        checkTrace cfg (addZeroEdges edges adds) rest
      | .oneNeg st zN elim der =>
        checkStrict cfg edges pos neg st && Nat.ble zN 4 &&
        elim.all (fun z w =>
          if Nat.beq z zN then true
          else
            let (cP, cN) := exprConstPN cfg pos neg none z
            checkSumGe (edges.get z) cP cN (rowVars cfg pos z) (rowVars cfg neg z) OFF w) &&
        (let (cP, cN) := exprConstPN cfg pos neg none zN
         checkImpose (edges.get zN) (Nat.add cP 1) cN
           (rowVars cfg pos zN ++ [BETA]) (rowVars cfg neg zN) der) &&
        checkTrace cfg (edges.set zN (edges.get zN ++ resEdges der)) rest
      | .twoNeg st z1 z2 elim bWit der =>
        checkStrict cfg edges pos neg st && Nat.ble z1 4 && Nat.ble z2 4 && !(Nat.beq z1 z2) &&
        elim.all (fun z w =>
          if Nat.beq z z1 || Nat.beq z z2 then true
          else
            let (cP, cN) := exprConstPN cfg pos neg none z
            checkSumGe (edges.get z) cP cN (rowVars cfg pos z) (rowVars cfg neg z) OFF w) &&
        (let (cP2, cN2) := exprConstPN cfg pos neg none z2
         checkSumGe (edges.get z2) cP2 cN2 (rowVars cfg pos z2 ++ [BETA]) (rowVars cfg neg z2) OFF bWit) &&
        (let (cP1, cN1) := exprConstPN cfg pos neg none z1
         checkImpose (edges.get z1) (Nat.add cP1 1) cN1
           (rowVars cfg pos z1) (rowVars cfg neg z1) der) &&
        checkTrace cfg (edges.set z1 (edges.get z1 ++ resEdges der)) rest

/-! ## Abstract Soundness Proof (pure algebra, zero semigroup imports) -/

section Soundness

private theorem nat_gt_of_ble_false {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  apply Classical.byContradiction
  intro hle
  have h1 : a ≤ b := by omega
  have h2 : Nat.ble a b = true := Nat.ble_eq.mpr h1
  simp [h] at h2

private theorem nat_beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

private theorem nat_ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro heq; subst heq; simp [Nat.beq_refl] at h

private theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl

variable (atom β : Nat → Int) (val : Nat → Nat → Int)
variable (inS : Int → Prop) (Fval : Int) (B0 B1 B2 : Int) (pfVal : Nat → Int)

def EdgesOK (z : Nat) (es : List Edge) : Prop :=
  ∀ e ∈ es, val z e.u - val z e.v ≥ (e.w : Int) - (OFF : Int)

def AllEdgesOK (edges : Vec5 (List Edge)) : Prop :=
  ∀ z, z < 5 → EdgesOK val z (edges.get z)

theorem getAt_mem {α : Type} : ∀ (xs : List α) (n : Nat) (x : α), getAt xs n = some x → x ∈ xs
  | [], _, _, h => by simp [getAt] at h
  | a :: xs, 0, x, h => by simp [getAt] at h; subst h; simp
  | a :: xs, n + 1, x, h => List.mem_cons_of_mem a (getAt_mem xs n x h)

theorem getAt_getAtD {α : Type} {xs : List α} {n : Nat} {x d : α} (h : getAt xs n = some x) :
    getAtD xs n d = x := by
  simp [getAtD, h]

theorem getAt_of_mem {α : Type} : ∀ {xs : List α} {x : α}, x ∈ xs → ∃ n, getAt xs n = some x
  | [], _, h => by simp at h
  | a :: xs, x, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · exact ⟨0, rfl⟩
    · obtain ⟨n, hn⟩ := getAt_of_mem hmem
      exact ⟨n + 1, hn⟩

theorem getAt_lt_length {α : Type} : ∀ (xs : List α) (k : Nat) (x : α), getAt xs k = some x → k < xs.length
  | [], _, _, h => by simp [getAt] at h
  | _ :: _, 0, _, _ => by simp
  | _ :: xs, k + 1, x, h => by simp only [getAt] at h; have := getAt_lt_length xs k x h; simp; omega

theorem vec5_all_iff {α : Type} (v : Vec5 α) (f : Nat → α → Bool) :
    v.all f = true ↔ ∀ z, z < 5 → f z (v.get z) = true := by
  simp only [Vec5.all, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ z hz
    have : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro h
    exact ⟨⟨⟨⟨h 0 (by omega), h 1 (by omega)⟩, h 2 (by omega)⟩, h 3 (by omega)⟩, h 4 (by omega)⟩

theorem vec5_get_set {α : Type} (v : Vec5 α) (z w : Nat) (x : α) (hz : z < 5) (hw : w < 5) :
    (v.set z x).get w = if w = z then x else v.get w := by
  have hz' : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
  have hw' : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by omega
  rcases hz' with rfl | rfl | rfl | rfl | rfl <;>
    rcases hw' with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem walkPath_sound {z : Nat} {es : List Edge} (hok : EdgesOK val z es) :
    ∀ path cur acc cnt cur' acc' cnt',
      walkPath es cur acc cnt path = some (cur', acc', cnt') →
      val z cur - val z cur' + (OFF : Int) * ((cnt' : Int) - (cnt : Int)) ≥ (acc' : Int) - (acc : Int) := by
  intro path
  induction path with
  | nil =>
    intro cur acc cnt cur' acc' cnt' h
    simp [walkPath] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    omega
  | cons ei rest ih =>
    intro cur acc cnt cur' acc' cnt' h
    simp only [walkPath] at h
    cases hget : getAt es ei with
    | none => simp [hget] at h
    | some e =>
      simp only [hget] at h
      by_cases hu : Nat.beq e.u cur = true
      · simp only [hu, ↓reduceIte] at h
        have hmem := getAt_mem es ei e hget
        have he := hok e hmem
        have hueq : e.u = cur := Nat.eq_of_beq_eq_true hu
        subst hueq
        have hrec := ih e.v (Nat.add acc e.w) (Nat.add cnt 1) cur' acc' cnt' h
        simp only [OFF, nat_add_eq, nat_sub_eq, nat_mul_eq] at he hrec ⊢
        omega
      · simp [hu] at h

theorem checkPath_sound {z : Nat} {es : List Edge} (hok : EdgesOK val z es)
    {u v dOff : Nat} {path : List Nat} (h : checkPath es u v dOff path = true) :
    val z u - val z v ≥ (dOff : Int) - (OFF : Int) := by
  unfold checkPath at h
  cases hw : walkPath es u OFF 0 path with
  | none => simp [hw] at h
  | some p =>
    rcases p with ⟨cur, acc, cnt⟩
    simp only [hw, Bool.and_eq_true] at h
    have hv : cur = v := Nat.eq_of_beq_eq_true h.1
    have hle : Nat.add dOff (Nat.mul OFF cnt) ≤ acc := Nat.le_of_ble_eq_true h.2
    subst hv
    have hs := walkPath_sound val hok path u OFF 0 cur acc cnt hw
    simp only [OFF, nat_add_eq, nat_sub_eq, nat_mul_eq] at hle hs ⊢
    omega

theorem sum_map_append {α : Type} (xs ys : List α) (f : α → Int) :
    ((xs ++ ys).map f).sum = (xs.map f).sum + (ys.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.cons_append, List.map_cons, List.sum_cons, ih]; omega

theorem sum_replicate_zero {z : Nat} (hz0 : val z ZERO = 0) (k : Nat) :
    ((List.replicate k ZERO).map (val z)).sum = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.map_cons, List.sum_cons, hz0, ih]; omega

theorem sum_padZero {z : Nat} (hz0 : val z ZERO = 0) (xs : List Nat) (n : Nat) :
    ((padZero xs n).map (val z)).sum = (xs.map (val z)).sum := by
  unfold padZero
  rw [sum_map_append, sum_replicate_zero val hz0]
  omega

theorem sumPaths_sound {z : Nat} {es : List Edge} (hok : EdgesOK val z es) (neg : List Nat) :
    ∀ pos perm paths acc cnt outAcc outCnt,
      sumPaths es neg pos perm paths acc cnt = some (outAcc, outCnt) →
      (pos.map (val z)).sum - (perm.map (fun pi => val z (getAtD neg pi ZERO))).sum +
        (OFF : Int) * ((outCnt : Int) - (cnt : Int)) ≥ (outAcc : Int) - (acc : Int) := by
  intro pos
  induction pos with
  | nil =>
    intro perm paths acc cnt outAcc outCnt h
    cases perm <;> cases paths <;> simp [sumPaths] at h
    rcases h with ⟨rfl, rfl⟩; simp
  | cons u us ih =>
    intro perm paths acc cnt outAcc outCnt h
    cases perm with
    | nil => simp [sumPaths] at h
    | cons pi ps =>
      cases paths with
      | nil => simp [sumPaths] at h
      | cons path rest =>
        simp only [sumPaths] at h
        cases hget : getAt neg pi with
        | none => simp [hget] at h
        | some v =>
          simp only [hget] at h
          cases hp : walkPath es u acc cnt path with
          | none => simp [hp] at h
          | some p =>
            rcases p with ⟨cur, acc', cnt'⟩
            simp only [hp] at h
            by_cases hcv : Nat.beq cur v = true
            · simp only [hcv, ↓reduceIte] at h
              have hv : cur = v := Nat.eq_of_beq_eq_true hcv
              subst hv
              have h1 := walkPath_sound val hok path u acc cnt cur acc' cnt' hp
              have h2 := ih ps rest acc' cnt' outAcc outCnt h
              have hgd : getAtD neg pi ZERO = cur := getAt_getAtD hget
              simp only [List.map_cons, List.sum_cons, hgd]
              simp only [OFF, nat_add_eq, nat_sub_eq, nat_mul_eq] at h1 h2 ⊢
              omega
            · simp [hcv] at h

private theorem mem_erase_of_ne {α : Type} [DecidableEq α] {a b : α} {l : List α}
    (hb : b ∈ l) (hne : b ≠ a) : b ∈ l.erase a := by
  induction l with
  | nil => simp at hb
  | cons x xs ih =>
    simp only [List.erase_cons]
    by_cases hxa : x = a
    · have hbeq : (x == a) = true := beq_iff_eq.mpr hxa
      simp only [hbeq, ↓reduceIte]
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact absurd hxa hne
      · exact hmem
    · have hbeq : (x == a) = false := beq_false_of_ne hxa
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact .inl rfl
      · exact .inr (ih hmem)

private theorem nodup_of_surj_same_len {l target : List Nat}
    (hlen : l.length = target.length) (hnd : target.Nodup)
    (hsurj : ∀ x ∈ target, x ∈ l) : l.Perm target := by
  induction target generalizing l with
  | nil =>
    cases l with
    | nil => exact List.Perm.nil
    | cons _ _ => simp at hlen
  | cons t ts ih =>
    have ht : t ∈ l := hsurj t (by simp)
    have hnd_ts : ts.Nodup := (List.nodup_cons.mp hnd).2
    have hnt : t ∉ ts := (List.nodup_cons.mp hnd).1
    have hperm1 : l.Perm (t :: l.erase t) := List.perm_cons_erase ht
    have hlen' : (l.erase t).length = ts.length := by
      have := hperm1.length_eq
      simp at this hlen
      omega
    have hsurj' : ∀ x ∈ ts, x ∈ l.erase t := by
      intro x hx
      exact mem_erase_of_ne (hsurj x (by simp [hx])) (fun h => hnt (h ▸ hx))
    exact hperm1.trans (List.Perm.cons t (ih hlen' hnd_ts hsurj'))

private theorem sum_perm_int (f : Nat → Int) {l1 l2 : List Nat} (hp : l1.Perm l2) :
    (l1.map f).sum = (l2.map f).sum := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [List.sum_cons, ih]
  | swap x y l => simp [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem map_range_getAtD (f : Nat → Int) (neg : List Nat) :
    ((List.range neg.length).map (fun pi => f (getAtD neg pi ZERO))).sum = (neg.map f).sum := by
  induction neg with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_cons,
      List.sum_cons, List.map_map]
    have h0 : getAtD (a :: l) 0 ZERO = a := rfl
    have hs : ∀ i, getAtD (a :: l) (i + 1) ZERO = getAtD l i ZERO := fun _ => rfl
    simp only [Function.comp_def, h0, hs]
    omega

private theorem isPerm_perm : ∀ {n : Nat} {perm : List Nat},
    isPerm n perm = true → perm.Perm (List.range n) := by
  have small : ∀ (k : Nat) (l : List Nat),
      (Nat.beq l.length k && (List.range k).all (fun x => l.contains x)) = true →
      l.Perm (List.range k) := by
    intro k l h
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem] at h
    apply nodup_of_surj_same_len
    · rw [List.length_range]; exact Nat.eq_of_beq_eq_true h.1
    · exact List.nodup_range
    · intro x hx; exact decide_eq_true_eq.mp (h.2 x hx)
  intro n perm hp
  match perm with
  | [] =>
    have hn : n = 0 := Nat.eq_of_beq_eq_true hp
    subst hn; exact small 0 [] rfl
  | [a] =>
    simp only [isPerm, Bool.and_eq_true] at hp
    have hn := Nat.eq_of_beq_eq_true hp.1
    have ha := Nat.eq_of_beq_eq_true hp.2
    subst hn; subst ha; exact small 1 [0] rfl
  | [a, b] =>
    simp only [isPerm, Bool.and_eq_true, Bool.or_eq_true] at hp
    have hn := Nat.eq_of_beq_eq_true hp.1
    subst hn
    rcases hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := Nat.eq_of_beq_eq_true h1; have := Nat.eq_of_beq_eq_true h2; subst_vars; exact small 2 [0, 1] rfl
    · have := Nat.eq_of_beq_eq_true h1; have := Nat.eq_of_beq_eq_true h2; subst_vars; exact small 2 [1, 0] rfl
  | [a, b, c] =>
    simp only [isPerm, Bool.and_eq_true, Bool.or_eq_true] at hp
    have hn := Nat.eq_of_beq_eq_true hp.1
    subst hn
    rcases hp.2 with (⟨ha, ⟨hb, hc⟩ | ⟨hb, hc⟩⟩ | ⟨ha, ⟨hb, hc⟩ | ⟨hb, hc⟩⟩) | ⟨ha, ⟨hb, hc⟩ | ⟨hb, hc⟩⟩ <;>
      (have := Nat.eq_of_beq_eq_true ha; have := Nat.eq_of_beq_eq_true hb; have := Nat.eq_of_beq_eq_true hc; subst_vars)
    · exact small 3 [0, 1, 2] rfl
    · exact small 3 [0, 2, 1] rfl
    · exact small 3 [1, 0, 2] rfl
    · exact small 3 [1, 2, 0] rfl
    · exact small 3 [2, 0, 1] rfl
    · exact small 3 [2, 1, 0] rfl
  | a :: b :: c :: d :: rest =>
    exact small n (a :: b :: c :: d :: rest) hp

theorem perm_sum_neg {z : Nat} {neg perm : List Nat}
    (hp : isPerm neg.length perm = true) :
    (perm.map (fun pi => val z (getAtD neg pi ZERO))).sum = (neg.map (val z)).sum := by
  rw [sum_perm_int (fun pi => val z (getAtD neg pi ZERO)) (isPerm_perm hp), map_range_getAtD]

private theorem walk2_sound {z : Nat} {es : List Edge} (hok : EdgesOK val z es)
    {cP cN dOff u0 v0 u1 v1 : Nat} {p0 p1 : List Nat}
    (h : walk2 es cP cN dOff u0 v0 u1 v1 p0 p1 = true) :
    ((cP : Int) - (cN : Int)) + (val z u0 + val z u1) - (val z v0 + val z v1) ≥ (dOff : Int) - (OFF : Int) := by
  unfold walk2 at h
  cases hw0 : walkPath es u0 (Nat.add OFF cP) 0 p0 with
  | none => rw [hw0] at h; simp at h
  | some q0 =>
    rcases q0 with ⟨c0, a0, k0⟩
    rw [hw0] at h; dsimp only at h
    by_cases hc0 : Nat.beq c0 v0 = true
    · simp only [hc0, ↓reduceIte] at h
      have heq0 := Nat.eq_of_beq_eq_true hc0; subst heq0
      cases hw1 : walkPath es u1 a0 k0 p1 with
      | none => rw [hw1] at h; simp at h
      | some q1 =>
        rcases q1 with ⟨c1, a1, k1⟩
        rw [hw1] at h; simp only [Bool.and_eq_true] at h
        have heq1 := Nat.eq_of_beq_eq_true h.1; subst heq1
        have hle := Nat.le_of_ble_eq_true h.2
        have s0 := walkPath_sound val hok p0 u0 (Nat.add OFF cP) 0 c0 a0 k0 hw0
        have s1 := walkPath_sound val hok p1 u1 a0 k0 c1 a1 k1 hw1
        simp only [OFF, nat_add_eq, nat_sub_eq, nat_mul_eq] at hle s0 s1 ⊢
        omega
    · simp [hc0] at h

private theorem walk3_sound {z : Nat} {es : List Edge} (hok : EdgesOK val z es)
    {cP cN dOff u0 v0 u1 v1 u2 v2 : Nat} {p0 p1 p2 : List Nat}
    (h : walk3 es cP cN dOff u0 v0 u1 v1 u2 v2 p0 p1 p2 = true) :
    ((cP : Int) - (cN : Int)) + (val z u0 + val z u1 + val z u2) - (val z v0 + val z v1 + val z v2) ≥ (dOff : Int) - (OFF : Int) := by
  unfold walk3 at h
  cases hw0 : walkPath es u0 (Nat.add OFF cP) 0 p0 with
  | none => rw [hw0] at h; simp at h
  | some q0 =>
    rcases q0 with ⟨c0, a0, k0⟩
    rw [hw0] at h; dsimp only at h
    by_cases hc0 : Nat.beq c0 v0 = true
    · simp only [hc0, ↓reduceIte] at h
      have heq0 := Nat.eq_of_beq_eq_true hc0; subst heq0
      cases hw1 : walkPath es u1 a0 k0 p1 with
      | none => rw [hw1] at h; simp at h
      | some q1 =>
        rcases q1 with ⟨c1, a1, k1⟩
        rw [hw1] at h; dsimp only at h
        by_cases hc1 : Nat.beq c1 v1 = true
        · simp only [hc1, ↓reduceIte] at h
          have heq1 := Nat.eq_of_beq_eq_true hc1; subst heq1
          cases hw2 : walkPath es u2 a1 k1 p2 with
          | none => rw [hw2] at h; simp at h
          | some q2 =>
            rcases q2 with ⟨c2, a2, k2⟩
            rw [hw2] at h; simp only [Bool.and_eq_true] at h
            have heq2 := Nat.eq_of_beq_eq_true h.1; subst heq2
            have hle := Nat.le_of_ble_eq_true h.2
            have s0 := walkPath_sound val hok p0 u0 (Nat.add OFF cP) 0 c0 a0 k0 hw0
            have s1 := walkPath_sound val hok p1 u1 a0 k0 c1 a1 k1 hw1
            have s2 := walkPath_sound val hok p2 u2 a1 k1 c2 a2 k2 hw2
            simp only [OFF, nat_add_eq, nat_sub_eq, nat_mul_eq] at hle s0 s1 s2 ⊢
            omega
        · simp [hc1] at h
    · simp [hc0] at h

private theorem walk3Perm_sound {z : Nat} {es : List Edge} (hok : EdgesOK val z es)
    {cP cN dOff u0 u1 u2 v0 v1 v2 : Nat} {perm : List Nat} {p0 p1 p2 : List Nat}
    (h : walk3Perm es cP cN dOff u0 u1 u2 v0 v1 v2 perm p0 p1 p2 = true) :
    ((cP : Int) - (cN : Int)) + (val z u0 + val z u1 + val z u2) - (val z v0 + val z v1 + val z v2) ≥ (dOff : Int) - (OFF : Int) := by
  unfold walk3Perm at h
  match perm with
  | [0, 1, 2] => exact walk3_sound val hok h
  | [0, 2, 1] => have := walk3_sound val hok h; omega
  | [1, 0, 2] => have := walk3_sound val hok h; omega
  | [1, 2, 0] => have := walk3_sound val hok h; omega
  | [2, 0, 1] => have := walk3_sound val hok h; omega
  | [2, 1, 0] => have := walk3_sound val hok h; omega
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at h
  | [a, b, c] =>
    split at h <;> first | (have := walk3_sound val hok h; omega) | simp at h

theorem checkSumGeGen_sound {z : Nat} (hz0 : val z ZERO = 0) {es : List Edge} (hok : EdgesOK val z es)
    {cP cN : Nat} {pos neg : List Nat} {dOff : Nat} {wit : SumWit}
    (h : checkSumGeGen es cP cN pos neg dOff wit = true) :
    ((cP : Int) - (cN : Int)) + (pos.map (val z)).sum - (neg.map (val z)).sum ≥ (dOff : Int) - (OFF : Int) := by
  unfold checkSumGeGen at h
  dsimp only at h
  let n := if Nat.ble pos.length neg.length then neg.length else pos.length
  let pl := padZero pos n
  let mn := padZero neg n
  change (if isPerm n wit.perm = true then
      match sumPaths es mn pl wit.perm wit.paths (Nat.add OFF cP) 0 with
      | some (acc, cnt) => Nat.ble (Nat.add (Nat.add dOff cN) (Nat.mul OFF cnt)) acc
      | none => false
    else false) = true at h
  by_cases hp : isPerm n wit.perm = true
  · simp only [hp, ↓reduceIte] at h
    cases hs : sumPaths es mn pl wit.perm wit.paths (Nat.add OFF cP) 0 with
    | none => rw [hs] at h; simp at h
    | some p =>
      rcases p with ⟨acc, cnt⟩
      simp only [hs] at h
      have hle : Nat.add (Nat.add dOff cN) (Nat.mul OFF cnt) ≤ acc := Nat.le_of_ble_eq_true h
      have h1 := sumPaths_sound val hok mn pl wit.perm wit.paths (Nat.add OFF cP) 0 acc cnt hs
      have hmn_len : mn.length = n := by
        simp only [mn, padZero, List.length_append, List.length_replicate, n]
        by_cases hbl : Nat.ble pos.length neg.length = true
        · simp [hbl]
        · have hgt : neg.length ≤ pos.length := by
            have := nat_gt_of_ble_false (Bool.eq_false_iff.mpr hbl); omega
          simp [hbl]; omega
      have h2 := perm_sum_neg val (z := z) (neg := mn) (perm := wit.perm) (by rwa [hmn_len])
      have hpl : (pl.map (val z)).sum = (pos.map (val z)).sum := sum_padZero val hz0 pos n
      have hmn : (mn.map (val z)).sum = (neg.map (val z)).sum := sum_padZero val hz0 neg n
      simp only [OFF, nat_add_eq, nat_sub_eq, nat_mul_eq] at hle h1 ⊢
      omega
  · simp [hp] at h

theorem checkSumGe_sound {z : Nat} (hz0 : val z ZERO = 0) {es : List Edge} (hok : EdgesOK val z es)
    {cP cN : Nat} {pos neg : List Nat} {dOff : Nat} {wit : SumWit}
    (h : checkSumGe es cP cN pos neg dOff wit = true) :
    ((cP : Int) - (cN : Int)) + (pos.map (val z)).sum - (neg.map (val z)).sum ≥ (dOff : Int) - (OFF : Int) := by
  unfold checkSumGe at h
  split at h
  · have := walk2_sound val hok h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · have := walk2_sound val hok h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · have := walk2_sound val hok h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · have := walk2_sound val hok h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · have := walk3Perm_sound val hok h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · have := walk3Perm_sound val hok h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · exact checkSumGeGen_sound val hz0 hok h

theorem dropAt_sum (f : Nat → Int) : ∀ (k : Nat) (l : List Nat) (a : Nat),
    getAt l k = some a →
    ((dropAt k l).map f).sum + f a = (l.map f).sum := by
  intro k
  induction k with
  | zero =>
    intro l a h
    cases l with
    | nil => simp [getAt] at h
    | cons x xs =>
      simp [getAt] at h; subst h
      simp [dropAt, List.sum_cons]; omega
  | succ k ih =>
    intro l a h
    cases l with
    | nil => simp [getAt] at h
    | cons x xs =>
      simp only [getAt] at h
      have hrec := ih xs a h
      simp only [dropAt, List.map_cons, List.sum_cons]
      omega

theorem dropAt_length {α : Type} : ∀ (k : Nat) (l : List α) (a : α),
    getAt l k = some a → (dropAt k l).length + 1 = l.length := by
  intro k
  induction k with
  | zero =>
    intro l a h
    cases l with
    | nil => simp [getAt] at h
    | cons _ _ => simp [dropAt]
  | succ k ih =>
    intro l a h
    cases l with
    | nil => simp [getAt] at h
    | cons _ xs =>
      simp only [getAt] at h
      have := ih xs a h
      simp [dropAt]; omega

theorem checkImpose_sound {z : Nat} (hz0 : val z ZERO = 0)
    {cP cN : Nat} {pos neg : List Nat}
    (hle : ((cP : Int) - (cN : Int)) + (pos.map (val z)).sum - (neg.map (val z)).sum ≤ 0) :
    ∀ res es, EdgesOK val z es →
      checkImpose es cP cN pos neg res = true → EdgesOK val z (es ++ resEdges res) := by
  intro res
  induction res with
  | nil =>
    intro es hok _
    simpa [resEdges] using hok
  | cons re rest ih =>
    intro es hok h
    unfold checkImpose at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨hok1, hrest⟩
    let n0 := if Nat.ble pos.length neg.length then neg.length else pos.length
    let n := if Nat.ble n0 1 then 1 else n0
    let pl := padZero pos n
    let mn := padZero neg n
    change (match getAt pl re.i, getAt mn re.j with
      | some a, some b =>
        Nat.beq b re.u && Nat.beq a re.v &&
        let remP := dropAt re.i pl
        let remM := dropAt re.j mn
        if isPerm remP.length re.perm = true then
          match sumPaths es remM remP re.perm re.paths (Nat.add OFF cP) 0 with
          | some (acc, cnt) => Nat.ble (Nat.add (Nat.add re.w cN) (Nat.mul OFF cnt)) acc
          | none => false
        else false
      | _, _ => false) = true at hok1
    have hstep : EdgesOK val z (es ++ [⟨re.u, re.v, re.w⟩]) := by
      cases ha : getAt pl re.i with
      | none => simp [ha] at hok1
      | some a =>
        cases hb : getAt mn re.j with
        | none => simp [ha, hb] at hok1
        | some b =>
          simp only [ha, hb, Bool.and_eq_true] at hok1
          rcases hok1 with ⟨⟨hbu, hav⟩, hbody⟩
          have hbuEq : b = re.u := Nat.eq_of_beq_eq_true hbu
          have havEq : a = re.v := Nat.eq_of_beq_eq_true hav
          by_cases hp : isPerm (dropAt re.i pl).length re.perm = true
          · simp only [hp, ↓reduceIte] at hbody
            cases hs : sumPaths es (dropAt re.j mn) (dropAt re.i pl) re.perm re.paths (Nat.add OFF cP) 0 with
            | none => rw [hs] at hbody; simp at hbody
            | some p =>
              rcases p with ⟨acc, cnt⟩
              simp only [hs] at hbody
              have hle_w : Nat.add (Nat.add re.w cN) (Nat.mul OFF cnt) ≤ acc := Nat.le_of_ble_eq_true hbody
              have h1 := sumPaths_sound val hok (dropAt re.j mn) (dropAt re.i pl) re.perm re.paths (Nat.add OFF cP) 0 acc cnt hs
              have hle_pos : pos.length ≤ n := by
                simp only [n, n0]
                by_cases h1' : Nat.ble pos.length neg.length = true
                · have := Nat.le_of_ble_eq_true h1'
                  by_cases h2' : Nat.ble neg.length 1 = true
                  · have := Nat.le_of_ble_eq_true h2'; simp [h1', h2']; omega
                  · simp [h1', h2']; omega
                · by_cases h2' : Nat.ble pos.length 1 = true
                  · have := Nat.le_of_ble_eq_true h2'; simp [h1', h2']; omega
                  · simp [h1', h2']
              have hle_neg : neg.length ≤ n := by
                simp only [n, n0]
                by_cases h1' : Nat.ble pos.length neg.length = true
                · by_cases h2' : Nat.ble neg.length 1 = true
                  · have := Nat.le_of_ble_eq_true h2'; simp [h1', h2']; omega
                  · simp [h1', h2']
                · have := nat_gt_of_ble_false (Bool.eq_false_iff.mpr h1')
                  by_cases h2' : Nat.ble pos.length 1 = true
                  · have := Nat.le_of_ble_eq_true h2'; simp [h1', h2']; omega
                  · simp [h1', h2']; omega
              have hpl_len : pl.length = n := by simp [pl, padZero]; omega
              have hmn_len : mn.length = n := by simp [mn, padZero]; omega
              have hda := dropAt_length re.i pl a ha
              have hdb := dropAt_length re.j mn b hb
              have hsame : (dropAt re.j mn).length = (dropAt re.i pl).length := by omega
              have h2 := perm_sum_neg val (z := z) (neg := dropAt re.j mn) (perm := re.perm) (by rwa [hsame])
              have hsa := dropAt_sum (val z) re.i pl a ha
              have hsb := dropAt_sum (val z) re.j mn b hb
              have hsp : (pl.map (val z)).sum = (pos.map (val z)).sum := sum_padZero val hz0 pos n
              have hsm : (mn.map (val z)).sum = (neg.map (val z)).sum := sum_padZero val hz0 neg n
              have hedge : val z re.u - val z re.v ≥ (re.w : Int) - (OFF : Int) := by
                rw [← hbuEq, ← havEq]
                simp only [OFF, nat_add_eq, nat_sub_eq, nat_mul_eq] at hle_w h1 ⊢
                omega
              intro e he
              rcases List.mem_append.mp he with he1 | he2
              · exact hok e he1
              · simp at he2; subst he2; exact hedge
          · simp [hp] at hbody
    have hrec := ih (es ++ [⟨re.u, re.v, re.w⟩]) hstep hrest
    simpa [resEdges, List.append_assoc] using hrec

theorem sumLowerSkip_sound {z : Nat} (hz0 : val z ZERO = 0) {es : List Edge} (hok : EdgesOK val z es) :
    ∀ u skip idx paths acc cnt outAcc outCnt,
      sumLowerSkip es skip idx u paths acc cnt = some (outAcc, outCnt) →
      (match skip with
       | none =>
         (u.map (val z)).sum + (OFF : Int) * ((outCnt : Int) - (cnt : Int)) ≥ (outAcc : Int) - (acc : Int)
       | some k =>
         if k < idx then
           (u.map (val z)).sum + (OFF : Int) * ((outCnt : Int) - (cnt : Int)) ≥ (outAcc : Int) - (acc : Int)
         else if k < idx + u.length then
           (u.map (val z)).sum - val z (getAtD u (k - idx) ZERO) +
             (OFF : Int) * ((outCnt : Int) - (cnt : Int)) ≥ (outAcc : Int) - (acc : Int)
         else
           (u.map (val z)).sum + (OFF : Int) * ((outCnt : Int) - (cnt : Int)) ≥ (outAcc : Int) - (acc : Int)) := by
  intro u
  induction u with
  | nil =>
    intro skip idx paths acc cnt outAcc outCnt h
    cases paths with
    | cons _ _ => simp [sumLowerSkip] at h
    | nil =>
      simp [sumLowerSkip] at h
      rcases h with ⟨rfl, rfl⟩
      cases skip with
      | none => simp
      | some k =>
        by_cases hlt : k < idx
        · simp [hlt]
        · have hlt0 : ¬ (k < idx + ([] : List Nat).length) := by simp; omega
          simp [hlt, hlt0]
  | cons x xs ih =>
    intro skip idx paths acc cnt outAcc outCnt h
    simp only [sumLowerSkip] at h
    cases skip with
    | none =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases paths with
      | nil => simp at h
      | cons p ps =>
        cases hp : walkPath es x acc cnt p with
        | none => simp [hp] at h
        | some q =>
          rcases q with ⟨cur, acc', cnt'⟩
          simp only [hp] at h
          by_cases hcz : Nat.beq cur ZERO = true
          · simp only [hcz, ↓reduceIte] at h
            have hczEq : cur = ZERO := Nat.eq_of_beq_eq_true hcz
            subst hczEq
            have hw := walkPath_sound val hok p x acc cnt ZERO acc' cnt' hp
            have hrec := ih none (Nat.add idx 1) ps acc' cnt' outAcc outCnt h
            simp only [OFF, nat_add_eq, nat_sub_eq, nat_mul_eq, List.map_cons, List.sum_cons] at hw hrec ⊢
            omega
          · simp [hcz] at h
    | some k =>
      dsimp only at h
      by_cases hsk : Nat.beq k idx = true
      · simp only [hsk, ↓reduceIte] at h
        have hkeq : k = idx := Nat.eq_of_beq_eq_true hsk
        subst hkeq
        have hrec := ih (some k) (Nat.add k 1) paths acc cnt outAcc outCnt h
        have hlt : k < Nat.add k 1 := by simp only [nat_add_eq]; omega
        simp only [hlt, ↓reduceIte] at hrec
        have hnot : ¬ (k < k) := by omega
        have hle : k < k + (x :: xs).length := by simp
        simp only [hnot, hle, ↓reduceIte, Nat.sub_self, List.map_cons, List.sum_cons]
        have hgd : getAtD (x :: xs) 0 ZERO = x := rfl
        rw [hgd]; omega
      · simp only [hsk, Bool.false_eq_true, ↓reduceIte] at h
        have hkne : k ≠ idx := fun heq => hsk (by simp [heq, Nat.beq_refl])
        cases paths with
        | nil => simp at h
        | cons p ps =>
          cases hp : walkPath es x acc cnt p with
          | none => simp [hp] at h
          | some q =>
            rcases q with ⟨cur, acc', cnt'⟩
            simp only [hp] at h
            by_cases hcz : Nat.beq cur ZERO = true
            · simp only [hcz, ↓reduceIte] at h
              have hczEq : cur = ZERO := Nat.eq_of_beq_eq_true hcz
              subst hczEq
              have hw := walkPath_sound val hok p x acc cnt ZERO acc' cnt' hp
              have hrec := ih (some k) (Nat.add idx 1) ps acc' cnt' outAcc outCnt h
              simp only [OFF, nat_add_eq, nat_sub_eq, nat_mul_eq, List.map_cons, List.sum_cons, List.length_cons] at hw hrec ⊢
              by_cases hlt : k < idx
              · have hlt1 : k < idx + 1 := by omega
                simp only [hlt, hlt1, ↓reduceIte] at hrec ⊢
                omega
              · have hnot1 : ¬ (k < idx + 1) := by omega
                simp only [hlt, hnot1, ↓reduceIte] at hrec ⊢
                by_cases hin : k < idx + (xs.length + 1)
                · have hin1 : k < idx + 1 + xs.length := by omega
                  simp only [hin, hin1, ↓reduceIte] at hrec ⊢
                  have hsub : k - idx = (k - (idx + 1)) + 1 := by omega
                  rw [hsub]
                  have hgd : getAtD (x :: xs) ((k - (idx + 1)) + 1) ZERO = getAtD xs (k - (idx + 1)) ZERO := rfl
                  rw [hgd]
                  omega
                · have hnin1 : ¬ (k < idx + 1 + xs.length) := by omega
                  simp only [hin, hnin1, ↓reduceIte] at hrec ⊢
                  omega
            · simp [hcz] at h

theorem checkSignedAdd_sound {z : Nat} (hz0 : val z ZERO = 0)
    {cP cN : Nat} {u : List Nat} {v : Nat}
    (hle : ((cP : Int) - (cN : Int)) + (u.map (val z)).sum - val z v ≤ -1) :
    ∀ added es, EdgesOK val z es →
      checkSignedAdd es cP cN u v added = true → EdgesOK val z (es ++ signedEdges v added) := by
  intro added
  induction added with
  | nil =>
    intro es hok _; simpa [signedEdges] using hok
  | cons se rest ih =>
    intro es hok h
    unfold checkSignedAdd at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨htarg, hbody⟩, hrest⟩
    have hstep : EdgesOK val z (es ++ [⟨v, se.target, se.w⟩]) := by
      cases hs : sumLowerSkip es se.skip 0 u se.paths (Nat.add (Nat.add OFF 1) cP) 0 with
      | none => rw [hs] at hbody; simp at hbody
      | some p =>
        rcases p with ⟨acc, cnt⟩
        simp only [hs] at hbody
        have hle_w : Nat.add (Nat.add se.w cN) (Nat.mul OFF cnt) ≤ acc := Nat.le_of_ble_eq_true hbody
        have hsum := sumLowerSkip_sound val hz0 hok u se.skip 0 se.paths (Nat.add (Nat.add OFF 1) cP) 0 acc cnt hs
        have hedge : val z v - val z se.target ≥ (se.w : Int) - (OFF : Int) := by
          cases hsk : se.skip with
          | none =>
            simp only [hsk] at htarg hsum
            have ht0 : se.target = ZERO := Nat.eq_of_beq_eq_true htarg
            rw [ht0]
            simp only [OFF, nat_add_eq, nat_sub_eq, nat_mul_eq] at hle_w hsum ⊢
            omega
          | some k =>
            simp only [hsk] at htarg hsum
            cases hgk : getAt u k with
            | none => simp [hgk] at htarg
            | some t =>
              simp only [hgk] at htarg
              have htt : se.target = t := Nat.eq_of_beq_eq_true htarg
              have hk : k < u.length := getAt_lt_length u k t hgk
              have hnot0 : ¬ (k < 0) := by omega
              simp only [hnot0, Nat.zero_add, hk, ↓reduceIte, Nat.sub_zero] at hsum
              rw [getAt_getAtD hgk] at hsum
              rw [htt]
              simp only [OFF, nat_add_eq, nat_sub_eq, nat_mul_eq] at hle_w hsum ⊢
              omega
        intro e he
        rcases List.mem_append.mp he with he1 | he2
        · exact hok e he1
        · simp at he2; subst he2; exact hedge
    have hrec := ih (es ++ [⟨v, se.target, se.w⟩]) hstep hrest
    simpa [signedEdges, List.append_assoc] using hrec

/-- Semantic model connecting `CaseCfg` to a real numerical semigroup `S`. -/
structure Model (cfg : CaseCfg) : Prop where
  valZero : ∀ z, z < 5 → val z ZERO = 0
  valBeta : ∀ z, z < 5 → val z BETA = β z
  betaPos : ∀ z, z < 5 → 1 ≤ β z
  layerEq : ∀ (t : Nat) (L : LayerSpec), getAt cfg.layers t = some L →
    pfVal t - (((L.d0 : Int) - OFF) * atom 0 + ((L.d2 : Int) - OFF) * atom 2) =
      ((L.pf0 : Int) - OFF) * B0 + ((L.pf1 : Int) - OFF) * B1 + ((L.pf2 : Int) - OFF) * B2
  fEq     : Fval =
    ((cfg.fVec.1 : Int) - OFF) * B0 + ((cfg.fVec.2.1 : Int) - OFF) * B1 + ((cfg.fVec.2.2 : Int) - OFF) * B2
  rowEq   : ∀ (r : Nat) (row : RowSpec), getAt cfg.rows r = some row →
    row.inp < 5 ∧
    pfVal row.layer + atom row.inp =
      val 0 (row.vars.get 0) * atom 0 + val 1 (row.vars.get 1) * atom 1 +
      val 2 (row.vars.get 2) * atom 2 + val 3 (row.vars.get 3) * atom 3 +
      val 4 (row.vars.get 4) * atom 4
  cone    : ∀ c : Nat → Int, (∀ z, z < 5 → 0 ≤ c z) →
    inS (c 0 * atom 0 + c 1 * atom 1 + c 2 * atom 2 + c 3 * atom 3 + c 4 * atom 4)
  outF    : ¬ inS Fval
  outPF   : ∀ (t : Nat) (L : LayerSpec), getAt cfg.layers t = some L → ¬ inS (pfVal t)
  outAdj  : ∀ (t : Nat) (L : LayerSpec) (h zForb : Nat), getAt cfg.layers t = some L →
    h < 5 → zForb < 5 → h ≠ zForb →
    hasBit (getAtD cfg.hiMask (Nat.add (Nat.mul 5 t) h) 31) zForb = false →
    ¬ inS (pfVal t + atom h - atom zForb)
  cancelC : ∀ D : Nat → Int,
    D 0 * atom 0 + D 1 * atom 1 + D 2 * atom 2 + D 3 * atom 3 + D 4 * atom 4 = 0 →
    (∃ z, z < 5 ∧ D z ≠ 0) →
    (∃ z, z < 5 ∧ 0 < D z) ∧
    ((∃ z1, z1 < 5 ∧ ∃ z2, z2 < 5 ∧ z1 ≠ z2 ∧ D z1 < 0 ∧ D z2 < 0) ∨
     (∃ z, z < 5 ∧ D z + β z + 1 ≤ 0))

def pnVal (pn : Nat × Nat) : Int := (pn.1 : Int) - (pn.2 : Int)

def exprVal (cfg : CaseCfg) (pos neg : List Nat) (adj : Option (Nat × Nat × Nat)) (z : Nat) : Int :=
  pnVal (exprConstPN cfg pos neg adj z) +
    ((rowVars cfg pos z).map (val z)).sum -
    ((rowVars cfg neg z).map (val z)).sum

private theorem row_eval_sum {cfg : CaseCfg}
    (M : Model atom β val inS Fval B0 B1 B2 pfVal cfg)
    {r : Nat} {row : RowSpec} {L : LayerSpec}
    (hr : getAt cfg.rows r = some row) (hL : getAt cfg.layers row.layer = some L) :
    (pnVal (rowConstPN cfg r 0) + val 0 (row.vars.get 0)) * atom 0 +
    (pnVal (rowConstPN cfg r 1) + val 1 (row.vars.get 1)) * atom 1 +
    (pnVal (rowConstPN cfg r 2) + val 2 (row.vars.get 2)) * atom 2 +
    (pnVal (rowConstPN cfg r 3) + val 3 (row.vars.get 3)) * atom 3 +
    (pnVal (rowConstPN cfg r 4) + val 4 (row.vars.get 4)) * atom 4 =
    ((L.pf0 : Int) - OFF) * B0 + ((L.pf1 : Int) - OFF) * B1 + ((L.pf2 : Int) - OFF) * B2 := by
  obtain ⟨hinp, hreq⟩ := M.rowEq r row hr
  have hleq := M.layerEq row.layer L hL
  have hrc0 : pnVal (rowConstPN cfg r 0) = (OFF : Int) - ((if Nat.beq 0 row.inp then 1 else 0) + L.d0 : Nat) := by
    simp [rowConstPN, pnVal, hr, hL]
  have hrc1 : pnVal (rowConstPN cfg r 1) = -((if Nat.beq 1 row.inp then 1 else 0 : Nat) : Int) := by
    simp [rowConstPN, pnVal, hr, hL]
  have hrc2 : pnVal (rowConstPN cfg r 2) = (OFF : Int) - ((if Nat.beq 2 row.inp then 1 else 0) + L.d2 : Nat) := by
    simp [rowConstPN, pnVal, hr, hL]
  have hrc3 : pnVal (rowConstPN cfg r 3) = -((if Nat.beq 3 row.inp then 1 else 0 : Nat) : Int) := by
    simp [rowConstPN, pnVal, hr, hL]
  have hrc4 : pnVal (rowConstPN cfg r 4) = -((if Nat.beq 4 row.inp then 1 else 0 : Nat) : Int) := by
    simp [rowConstPN, pnVal, hr, hL]
  rw [hrc0, hrc1, hrc2, hrc3, hrc4]
  have h01 : row.inp = 0 ∨ row.inp = 1 ∨ row.inp = 2 ∨ row.inp = 3 ∨ row.inp = 4 := by omega
  rcases h01 with h | h | h | h | h <;>
    simp [h, Int.add_mul, Int.sub_mul, Int.neg_mul, Nat.add_comm] at hleq hreq ⊢ <;> omega

private theorem list_eval_sum {cfg : CaseCfg}
    (M : Model atom β val inS Fval B0 B1 B2 pfVal cfg) :
    ∀ rs s0 s1 s2 k,
      sumPF cfg rs = some (s0, s1, s2, k) →
      (pnVal (sumRowConstPN cfg 0 rs) + ((rowVars cfg rs 0).map (val 0)).sum) * atom 0 +
      (pnVal (sumRowConstPN cfg 1 rs) + ((rowVars cfg rs 1).map (val 1)).sum) * atom 1 +
      (pnVal (sumRowConstPN cfg 2 rs) + ((rowVars cfg rs 2).map (val 2)).sum) * atom 2 +
      (pnVal (sumRowConstPN cfg 3 rs) + ((rowVars cfg rs 3).map (val 3)).sum) * atom 3 +
      (pnVal (sumRowConstPN cfg 4 rs) + ((rowVars cfg rs 4).map (val 4)).sum) * atom 4 =
      ((s0 : Int) - OFF * k) * B0 + ((s1 : Int) - OFF * k) * B1 + ((s2 : Int) - OFF * k) * B2 := by
  intro rs
  induction rs with
  | nil =>
    intro s0 s1 s2 k h
    simp [sumPF] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    simp [sumRowConstPN, pnVal, rowVars]
  | cons r rs ih =>
    intro s0 s1 s2 k h
    simp only [sumPF] at h
    cases hr : getAt cfg.rows r with
    | none => simp [hr] at h
    | some row =>
      cases hL : getAt cfg.layers row.layer with
      | none => simp [hr, hL] at h
      | some L =>
        cases hrest : sumPF cfg rs with
        | none => simp [hr, hL, hrest] at h
        | some q =>
          rcases q with ⟨q0, q1, q2, qk⟩
          simp only [hr, hL, hrest, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          have h1 := row_eval_sum atom β val inS Fval B0 B1 B2 pfVal M hr hL
          have h2 := ih q0 q1 q2 qk hrest
          have hsc : ∀ z, pnVal (sumRowConstPN cfg z (r :: rs)) =
              pnVal (rowConstPN cfg r z) + pnVal (sumRowConstPN cfg z rs) := by
            intro z; simp only [sumRowConstPN, pnVal, nat_add_eq]; omega
          rw [hsc 0, hsc 1, hsc 2, hsc 3, hsc 4]
          simp only [rowVars, List.map_cons, List.sum_cons, hr] at h2 ⊢
          have hmul : ∀ a b c : Int, (a + b) * c = a * c + b * c := Int.add_mul
          have hsub : ∀ a b c : Int, (a - b) * c = a * c - b * c := Int.sub_mul
          simp only [nat_add_eq, Int.natCast_add, Int.ofNat_one, hmul, hsub, Int.mul_add, Int.mul_one] at h1 h2 ⊢
          omega

private theorem adj_eval_sum {cfg : CaseCfg}
    {h zForb t : Nat} {L : LayerSpec}
    (hL : getAt cfg.layers t = some L) (hh : h < 5) (hz : zForb < 5) :
    pnVal (adjConstPN cfg (some (h, zForb, t)) 0) * atom 0 +
    pnVal (adjConstPN cfg (some (h, zForb, t)) 1) * atom 1 +
    pnVal (adjConstPN cfg (some (h, zForb, t)) 2) * atom 2 +
    pnVal (adjConstPN cfg (some (h, zForb, t)) 3) * atom 3 +
    pnVal (adjConstPN cfg (some (h, zForb, t)) 4) * atom 4 =
    (((L.d0 : Int) - OFF) * atom 0 + ((L.d2 : Int) - OFF) * atom 2) + atom h - atom zForb := by
  have ha0 : pnVal (adjConstPN cfg (some (h, zForb, t)) 0) =
      ((L.d0 + (if Nat.beq 0 h then 1 else 0) : Nat) : Int) - ((OFF + (if Nat.beq 0 zForb then 1 else 0) : Nat) : Int) := by
    simp [adjConstPN, pnVal, hL]
  have ha1 : pnVal (adjConstPN cfg (some (h, zForb, t)) 1) =
      ((if Nat.beq 1 h then 1 else 0 : Nat) : Int) - ((if Nat.beq 1 zForb then 1 else 0 : Nat) : Int) := by
    simp [adjConstPN, pnVal, hL]
  have ha2 : pnVal (adjConstPN cfg (some (h, zForb, t)) 2) =
      ((L.d2 + (if Nat.beq 2 h then 1 else 0) : Nat) : Int) - ((OFF + (if Nat.beq 2 zForb then 1 else 0) : Nat) : Int) := by
    simp [adjConstPN, pnVal, hL]
  have ha3 : pnVal (adjConstPN cfg (some (h, zForb, t)) 3) =
      ((if Nat.beq 3 h then 1 else 0 : Nat) : Int) - ((if Nat.beq 3 zForb then 1 else 0 : Nat) : Int) := by
    simp [adjConstPN, pnVal, hL]
  have ha4 : pnVal (adjConstPN cfg (some (h, zForb, t)) 4) =
      ((if Nat.beq 4 h then 1 else 0 : Nat) : Int) - ((if Nat.beq 4 zForb then 1 else 0 : Nat) : Int) := by
    simp [adjConstPN, pnVal, hL]
  rw [ha0, ha1, ha2, ha3, ha4]
  have hh' : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by omega
  have hz' : zForb = 0 ∨ zForb = 1 ∨ zForb = 2 ∨ zForb = 3 ∨ zForb = 4 := by omega
  rcases hh' with rfl | rfl | rfl | rfl | rfl <;>
    rcases hz' with rfl | rfl | rfl | rfl | rfl <;>
    simp [Int.add_mul, Int.sub_mul] <;> omega

private theorem pnVal_exprConst (cfg : CaseCfg) (pos neg : List Nat)
    (adj : Option (Nat × Nat × Nat)) (z : Nat) :
    pnVal (exprConstPN cfg pos neg adj z) =
      pnVal (sumRowConstPN cfg z pos) - pnVal (sumRowConstPN cfg z neg) + pnVal (adjConstPN cfg adj z) := by
  simp only [exprConstPN, pnVal, nat_add_eq]; omega

theorem validZero_eval {cfg : CaseCfg}
    (M : Model atom β val inS Fval B0 B1 B2 pfVal cfg)
    {pos neg : List Nat} (hv : validZero cfg pos neg = true) :
    exprVal val cfg pos neg none 0 * atom 0 +
    exprVal val cfg pos neg none 1 * atom 1 +
    exprVal val cfg pos neg none 2 * atom 2 +
    exprVal val cfg pos neg none 3 * atom 3 +
    exprVal val cfg pos neg none 4 * atom 4 = 0 := by
  unfold validZero at hv
  cases hp : sumPF cfg pos with
  | none => simp [hp] at hv
  | some sp =>
    cases hn : sumPF cfg neg with
    | none => simp [hp, hn] at hv
    | some sn =>
      rcases sp with ⟨p0, p1, p2, kp⟩
      rcases sn with ⟨n0, n1, n2, kn⟩
      simp only [hp, hn, eqSamePF, Bool.and_eq_true] at hv
      have e0 := Nat.eq_of_beq_eq_true hv.1.1
      have e1 := Nat.eq_of_beq_eq_true hv.1.2
      have e2 := Nat.eq_of_beq_eq_true hv.2
      have h1 := list_eval_sum atom β val inS Fval B0 B1 B2 pfVal M pos p0 p1 p2 kp hp
      have h2 := list_eval_sum atom β val inS Fval B0 B1 B2 pfVal M neg n0 n1 n2 kn hn
      have c0 : (p0 : Int) - OFF * kp = (n0 : Int) - OFF * kn := by simp only [OFF, nat_add_eq, nat_sub_eq, nat_mul_eq] at e0 ⊢; omega
      have c1 : (p1 : Int) - OFF * kp = (n1 : Int) - OFF * kn := by simp only [OFF, nat_add_eq, nat_sub_eq, nat_mul_eq] at e1 ⊢; omega
      have c2 : (p2 : Int) - OFF * kp = (n2 : Int) - OFF * kn := by simp only [OFF, nat_add_eq, nat_sub_eq, nat_mul_eq] at e2 ⊢; omega
      rw [c0, c1, c2] at h1
      unfold exprVal
      simp only [pnVal_exprConst, adjConstPN]
      simp only [pnVal, Int.sub_self, Int.add_zero, Int.sub_mul, Int.add_mul] at h1 h2 ⊢
      omega

theorem validOutside_neg {cfg : CaseCfg}
    (M : Model atom β val inS Fval B0 B1 B2 pfVal cfg)
    {neg : Nat} {pos : List Nat} {adj : Option (Nat × Nat × Nat)}
    (hv : validOutside cfg neg pos adj = true) :
    ∃ z, z < 5 ∧ exprVal val cfg pos [neg] adj z ≤ -1 := by
  have hout : ¬ inS (
      exprVal val cfg pos [neg] adj 0 * atom 0 +
      exprVal val cfg pos [neg] adj 1 * atom 1 +
      exprVal val cfg pos [neg] adj 2 * atom 2 +
      exprVal val cfg pos [neg] adj 3 * atom 3 +
      exprVal val cfg pos [neg] adj 4 * atom 4) := by
    unfold validOutside at hv
    cases hp : sumPF cfg pos with
    | none => simp [hp] at hv
    | some sp =>
      cases hn : sumPF cfg [neg] with
      | none => simp [hp, hn] at hv
      | some sn =>
        rcases sp with ⟨p0, p1, p2, kp⟩
        rcases sn with ⟨n0, n1, n2, kn⟩
        simp only [hp, hn] at hv
        have h1 := list_eval_sum atom β val inS Fval B0 B1 B2 pfVal M pos p0 p1 p2 kp hp
        have h2 := list_eval_sum atom β val inS Fval B0 B1 B2 pfVal M [neg] n0 n1 n2 kn hn
        have diff_eq : ∀ g0 g1 g2,
            eqDiffPF p0 p1 p2 kp n0 n1 n2 kn g0 g1 g2 = true →
            ((p0 : Int) - OFF * kp) - ((n0 : Int) - OFF * kn) = (g0 : Int) - OFF ∧
            ((p1 : Int) - OFF * kp) - ((n1 : Int) - OFF * kn) = (g1 : Int) - OFF ∧
            ((p2 : Int) - OFF * kp) - ((n2 : Int) - OFF * kn) = (g2 : Int) - OFF := by
          intro g0 g1 g2 he
          simp only [eqDiffPF, Bool.and_eq_true] at he
          have e0 := Nat.eq_of_beq_eq_true he.1.1
          have e1 := Nat.eq_of_beq_eq_true he.1.2
          have e2 := Nat.eq_of_beq_eq_true he.2
          simp only [OFF, nat_add_eq, nat_sub_eq, nat_mul_eq] at e0 e1 e2 ⊢
          refine ⟨by omega, by omega, by omega⟩
        cases adj with
        | none =>
          simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hv
          have heval :
              exprVal val cfg pos [neg] none 0 * atom 0 +
              exprVal val cfg pos [neg] none 1 * atom 1 +
              exprVal val cfg pos [neg] none 2 * atom 2 +
              exprVal val cfg pos [neg] none 3 * atom 3 +
              exprVal val cfg pos [neg] none 4 * atom 4 =
              (((p0 : Int) - OFF * kp) - ((n0 : Int) - OFF * kn)) * B0 +
              (((p1 : Int) - OFF * kp) - ((n1 : Int) - OFF * kn)) * B1 +
              (((p2 : Int) - OFF * kp) - ((n2 : Int) - OFF * kn)) * B2 := by
            unfold exprVal
            simp only [pnVal_exprConst, adjConstPN]
            simp only [pnVal, Int.sub_self, Int.add_zero, Int.sub_mul, Int.add_mul] at h1 h2 ⊢
            omega
          rw [heval]
          rcases hv with hF | ⟨L, hLmem, ⟨hLpf, hLd0⟩, hLd2⟩
          · obtain ⟨c0, c1, c2⟩ := diff_eq _ _ _ hF
            rw [c0, c1, c2, ← M.fEq]; exact M.outF
          · obtain ⟨t, hLt⟩ := getAt_of_mem hLmem
            have hLeq := M.layerEq t L hLt
            obtain ⟨c0, c1, c2⟩ := diff_eq _ _ _ hLpf
            have hd0 : L.d0 = OFF := Nat.eq_of_beq_eq_true hLd0
            have hd2 : L.d2 = OFF := Nat.eq_of_beq_eq_true hLd2
            rw [hd0, hd2] at hLeq
            rw [c0, c1, c2]
            have : ((L.pf0 : Int) - OFF) * B0 + ((L.pf1 : Int) - OFF) * B1 + ((L.pf2 : Int) - OFF) * B2 = pfVal t := by
              omega
            rw [this]; exact M.outPF t L hLt
        | some ad =>
          rcases ad with ⟨h, zForb, t⟩
          simp only at hv
          cases hLt : getAt cfg.layers t with
          | none => simp [hLt] at hv
          | some L =>
            simp only [hLt, Bool.and_eq_true, Bool.not_eq_true'] at hv
            rcases hv with ⟨⟨⟨⟨hhb, hzb⟩, hneb⟩, hpf⟩, hbit⟩
            have hh : h < 5 := by have := Nat.le_of_ble_eq_true hhb; omega
            have hz : zForb < 5 := by have := Nat.le_of_ble_eq_true hzb; omega
            have hne : h ≠ zForb := fun e => by subst e; simp at hneb
            have hadj := adj_eval_sum atom hLt hh hz
            have hLeq := M.layerEq t L hLt
            obtain ⟨c0, c1, c2⟩ := diff_eq _ _ _ hpf
            have heval :
                exprVal val cfg pos [neg] (some (h, zForb, t)) 0 * atom 0 +
                exprVal val cfg pos [neg] (some (h, zForb, t)) 1 * atom 1 +
                exprVal val cfg pos [neg] (some (h, zForb, t)) 2 * atom 2 +
                exprVal val cfg pos [neg] (some (h, zForb, t)) 3 * atom 3 +
                exprVal val cfg pos [neg] (some (h, zForb, t)) 4 * atom 4 =
                pfVal t + atom h - atom zForb := by
              unfold exprVal
              simp only [pnVal_exprConst]
              simp only [Int.sub_mul, Int.add_mul] at h1 h2 hadj ⊢
              rw [← c0, ← c1, ← c2] at hLeq
              simp only [Int.sub_mul] at hLeq
              omega
            rw [heval]
            exact M.outAdj t L h zForb hLt hh hz hne hbit
  apply Classical.byContradiction
  intro hall
  apply hout
  apply M.cone (exprVal val cfg pos [neg] adj)
  intro z hz
  apply Classical.byContradiction
  intro hlt
  exact hall ⟨z, hz, by omega⟩

theorem checkStrict_sound {cfg : CaseCfg}
    (M : Model atom β val inS Fval B0 B1 B2 pfVal cfg)
    {edges : Vec5 (List Edge)} (hok : AllEdgesOK val edges)
    {pos neg : List Nat} {st : StrictWit}
    (h : checkStrict cfg edges pos neg st = true) :
    ∃ z, z < 5 ∧ exprVal val cfg pos neg none z ≠ 0 := by
  unfold checkStrict at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨hzb, hsum⟩
  have hz : st.z < 5 := by have := Nat.le_of_ble_eq_true hzb; omega
  refine ⟨st.z, hz, ?_⟩
  cases his : st.isPos
  · simp only [his, Bool.false_eq_true, ↓reduceIte] at hsum
    have hs := checkSumGe_sound val (M.valZero st.z hz) (hok st.z hz) hsum
    simp only [exprVal, pnVal, OFF, nat_add_eq, nat_sub_eq, nat_mul_eq] at hs ⊢; omega
  · simp only [his, ↓reduceIte] at hsum
    have hs := checkSumGe_sound val (M.valZero st.z hz) (hok st.z hz) hsum
    simp only [exprVal, pnVal, OFF, nat_add_eq, nat_sub_eq, nat_mul_eq] at hs ⊢; omega

theorem checkZeroCert_sound {cfg : CaseCfg}
    (M : Model atom β val inS Fval B0 B1 B2 pfVal cfg)
    {edges : Vec5 (List Edge)} (hok : AllEdgesOK val edges)
    {pos neg : List Nat} (hv : validZero cfg pos neg = true)
    {zc : ZeroCert} (h : checkZeroCert cfg edges pos neg zc = true) :
    ∀ z, z < 5 → exprVal val cfg pos neg none z = 0 := by
  have hzero := validZero_eval atom β val inS Fval B0 B1 B2 pfVal M hv
  intro z hz
  apply Classical.byContradiction
  intro hne
  obtain ⟨⟨zp, hzp, hpos⟩, hneg⟩ := M.cancelC (exprVal val cfg pos neg none) hzero ⟨z, hz, hne⟩
  cases zc with
  | noNeg wits =>
    simp only [checkZeroCert, vec5_all_iff] at h
    rcases hneg with ⟨z1, hz1, _, _, _, hlt, _⟩ | ⟨z1, hz1, hlt⟩
    · have hs := checkSumGe_sound val (M.valZero z1 hz1) (hok z1 hz1) (h z1 hz1)
      simp only [exprVal, pnVal, OFF, nat_add_eq, nat_sub_eq, nat_mul_eq] at hlt hs; omega
    · have hs := checkSumGe_sound val (M.valZero z1 hz1) (hok z1 hz1) (h z1 hz1)
      have hb := M.betaPos z1 hz1
      simp only [exprVal, pnVal, OFF, nat_add_eq, nat_sub_eq, nat_mul_eq] at hlt hs; omega
  | noPos wits =>
    simp only [checkZeroCert, vec5_all_iff] at h
    have hs := checkSumGe_sound val (M.valZero zp hzp) (hok zp hzp) (h zp hzp)
    simp only [exprVal, pnVal, OFF, nat_add_eq, nat_sub_eq, nat_mul_eq] at hpos hs; omega
  | oneNegNoB zN wits bWit =>
    simp only [checkZeroCert, Bool.and_eq_true, vec5_all_iff] at h
    rcases h with ⟨hzNb, hall⟩
    rcases hneg with ⟨z1, hz1, z2, hz2, h12, hlt1, hlt2⟩ | ⟨z1, hz1, hlt1⟩
    · by_cases h1 : z1 = zN
      · have h2 : z2 ≠ zN := fun e => h12 (h1.trans e.symm)
        have h2' := hall z2 hz2
        have hbeq : Nat.beq z2 zN = false := nat_beq_false h2
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h2'
        have hs := checkSumGe_sound val (M.valZero z2 hz2) (hok z2 hz2) h2'
        simp only [exprVal, pnVal, OFF, nat_add_eq, nat_sub_eq, nat_mul_eq] at hlt2 hs; omega
      · have h1' := hall z1 hz1
        have hbeq : Nat.beq z1 zN = false := nat_beq_false h1
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h1'
        have hs := checkSumGe_sound val (M.valZero z1 hz1) (hok z1 hz1) h1'
        simp only [exprVal, pnVal, OFF, nat_add_eq, nat_sub_eq, nat_mul_eq] at hlt1 hs; omega
    · by_cases h1 : z1 = zN
      · subst h1
        have h1' := hall z1 hz1
        have hbeq : Nat.beq z1 z1 = true := Nat.beq_refl z1
        simp only [hbeq, ↓reduceIte] at h1'
        have hs := checkSumGe_sound val (M.valZero z1 hz1) (hok z1 hz1) h1'
        rw [sum_map_append] at hs
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, M.valBeta z1 hz1] at hs
        simp only [exprVal, pnVal, OFF, nat_add_eq, nat_sub_eq, nat_mul_eq] at hlt1 hs; omega
      · have h1' := hall z1 hz1
        have hbeq : Nat.beq z1 zN = false := nat_beq_false h1
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h1'
        have hs := checkSumGe_sound val (M.valZero z1 hz1) (hok z1 hz1) h1'
        have hb := M.betaPos z1 hz1
        simp only [exprVal, pnVal, OFF, nat_add_eq, nat_sub_eq, nat_mul_eq] at hlt1 hs; omega

theorem checkZeroAdds_sound {cfg : CaseCfg}
    (M : Model atom β val inS Fval B0 B1 B2 pfVal cfg)
    {pos neg : List Nat}
    (hzero : ∀ z, z < 5 → exprVal val cfg pos neg none z = 0) :
    ∀ adds edges, AllEdgesOK val edges →
      checkZeroAdds cfg pos neg edges adds = true →
      AllEdgesOK val (addZeroEdges edges adds) := by
  intro adds
  induction adds with
  | nil =>
    intro edges hok _; exact hok
  | cons item rest ih =>
    rcases item with ⟨z, isNeg, der⟩
    intro edges hok h
    unfold checkZeroAdds at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨hzb, hder⟩, hrest⟩
    have hz : z < 5 := by have := Nat.le_of_ble_eq_true hzb; omega
    have hdz := hzero z hz
    simp only [exprVal, pnVal] at hdz
    have hok_z : EdgesOK val z (edges.get z ++ resEdges der) := by
      cases isNeg
      · simp only [Bool.not_false, ↓reduceIte] at hder
        exact checkImpose_sound val (M.valZero z hz) (by omega) der (edges.get z) (hok z hz) hder
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hder
        exact checkImpose_sound val (M.valZero z hz) (by omega) der (edges.get z) (hok z hz) hder
    have hok' : AllEdgesOK val (edges.set z (edges.get z ++ resEdges der)) := by
      intro w hw
      rw [vec5_get_set edges z w _ hz hw]
      by_cases heq : w = z
      · subst heq; simp only [↓reduceIte]; exact hok_z
      · simp only [heq, ↓reduceIte]; exact hok w hw
    exact ih (edges.set z (edges.get z ++ resEdges der)) hok' hrest

/-- **Master Soundness Theorem of `Chk202` (linear-time thunk-free pure-`Nat` engine)**:
    If `checkTrace cfg edges steps = true` and `Model` + `AllEdgesOK` hold, then `False`. -/
theorem checkTrace_sound {cfg : CaseCfg}
    (M : Model atom β val inS Fval B0 B1 B2 pfVal cfg) :
    ∀ steps edges, AllEdgesOK val edges → checkTrace cfg edges steps = true → False := by
  intro steps
  induction steps with
  | nil =>
    intro _ _ h; simp [checkTrace] at h
  | cons step rest ih =>
    intro edges hok h
    cases step with
    | cycle z start path =>
      simp only [checkTrace, Bool.and_eq_true] at h
      have hz : z < 5 := by have := Nat.le_of_ble_eq_true h.1; omega
      have hp := checkPath_sound val (hok z hz) h.2
      simp only [OFF, nat_add_eq] at hp; omega
    | signedEnd neg pos adj wits =>
      simp only [checkTrace, Bool.and_eq_true, vec5_all_iff] at h
      obtain ⟨z, hz, hneg⟩ := validOutside_neg atom β val inS Fval B0 B1 B2 pfVal M h.1
      have hs := checkSumGe_sound val (M.valZero z hz) (hok z hz) (h.2 z hz)
      simp only [exprVal, pnVal, OFF, nat_add_eq, nat_sub_eq, nat_mul_eq] at hneg hs
      omega
    | signedAdd neg pos adj zStar vVar elim added =>
      simp only [checkTrace, Bool.and_eq_true, vec5_all_iff] at h
      rcases h with ⟨⟨⟨⟨⟨hv, hzSb⟩, hvEqB⟩, helim⟩, hadd⟩, hrest⟩
      have hzS : zStar < 5 := by have := Nat.le_of_ble_eq_true hzSb; omega
      have hvEq : vVar = match getAt cfg.rows neg with | some r => r.vars.get zStar | none => ZERO :=
        Nat.eq_of_beq_eq_true hvEqB
      obtain ⟨z, hz, hneg⟩ := validOutside_neg atom β val inS Fval B0 B1 B2 pfVal M hv
      have hzEq : z = zStar := by
        apply Classical.byContradiction
        intro hne
        have h1 := helim z hz
        have hbeq : Nat.beq z zStar = false := nat_beq_false hne
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h1
        have hs := checkSumGe_sound val (M.valZero z hz) (hok z hz) h1
        simp only [exprVal, pnVal, OFF, nat_add_eq, nat_sub_eq, nat_mul_eq] at hneg hs
        omega
      subst hzEq
      simp only [exprVal, pnVal] at hneg
      have hvn : ((rowVars cfg [neg] z).map (val z)).sum = val z vVar := by
        simp [rowVars, hvEq]
      rw [hvn] at hneg
      have hes' := checkSignedAdd_sound val (M.valZero z hz) hneg added (edges.get z) (hok z hz) hadd
      have hok' : AllEdgesOK val (edges.set z (edges.get z ++ signedEdges vVar added)) := by
        intro w hw
        rw [vec5_get_set edges z w _ hz hw]
        by_cases heq : w = z
        · subst heq; simp only [↓reduceIte]; exact hes'
        · simp only [heq, ↓reduceIte]; exact hok w hw
      exact ih _ hok' hrest
    | cancel pos neg mode =>
      simp only [checkTrace, Bool.and_eq_true] at h
      rcases h with ⟨hv, hmode⟩
      cases mode with
      | zeroEnd st zc =>
        simp only [Bool.and_eq_true] at hmode
        obtain ⟨z, hz, hne⟩ := checkStrict_sound atom β val inS Fval B0 B1 B2 pfVal M hok hmode.1
        have h0 := checkZeroCert_sound atom β val inS Fval B0 B1 B2 pfVal M hok hv hmode.2 z hz
        exact hne h0
      | zeroAdd zc adds =>
        simp only [Bool.and_eq_true] at hmode
        rcases hmode with ⟨⟨hzc, hadds⟩, hrest⟩
        have h0 := checkZeroCert_sound atom β val inS Fval B0 B1 B2 pfVal M hok hv hzc
        have hok' := checkZeroAdds_sound atom β val inS Fval B0 B1 B2 pfVal M h0 adds edges hok hadds
        exact ih _ hok' hrest
      | oneNeg st zN elim der =>
        simp only [Bool.and_eq_true, vec5_all_iff] at hmode
        rcases hmode with ⟨⟨⟨⟨hst, hzNb⟩, helim⟩, hder⟩, hrest⟩
        have hzN : zN < 5 := by have := Nat.le_of_ble_eq_true hzNb; omega
        have hne := checkStrict_sound atom β val inS Fval B0 B1 B2 pfVal M hok hst
        have hzero := validZero_eval atom β val inS Fval B0 B1 B2 pfVal M hv
        obtain ⟨_, hneg⟩ := M.cancelC (exprVal val cfg pos neg none) hzero hne
        have hle : ((Nat.add (exprConstPN cfg pos neg none zN).1 1 : Int) -
            (exprConstPN cfg pos neg none zN).2) +
            ((rowVars cfg pos zN ++ [BETA]).map (val zN)).sum -
            ((rowVars cfg neg zN).map (val zN)).sum ≤ 0 := by
          rw [sum_map_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, M.valBeta zN hzN]
          rcases hneg with ⟨z1, hz1, z2, hz2, h12, hlt1, hlt2⟩ | ⟨z1, hz1, hlt1⟩
          · exfalso
            by_cases h1 : z1 = zN
            · have h2 : z2 ≠ zN := fun e => h12 (h1.trans e.symm)
              have h2' := helim z2 hz2
              have hbeq : Nat.beq z2 zN = false := nat_beq_false h2
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h2'
              have hs := checkSumGe_sound val (M.valZero z2 hz2) (hok z2 hz2) h2'
              simp only [exprVal, pnVal, OFF, nat_add_eq, nat_sub_eq, nat_mul_eq] at hlt2 hs; omega
            · have h1' := helim z1 hz1
              have hbeq : Nat.beq z1 zN = false := nat_beq_false h1
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h1'
              have hs := checkSumGe_sound val (M.valZero z1 hz1) (hok z1 hz1) h1'
              simp only [exprVal, pnVal, OFF, nat_add_eq, nat_sub_eq, nat_mul_eq] at hlt1 hs; omega
          · by_cases h1 : z1 = zN
            · subst h1; simp only [exprVal, pnVal, nat_add_eq, nat_sub_eq, nat_mul_eq] at hlt1 ⊢; omega
            · exfalso
              have h1' := helim z1 hz1
              have hbeq : Nat.beq z1 zN = false := nat_beq_false h1
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h1'
              have hs := checkSumGe_sound val (M.valZero z1 hz1) (hok z1 hz1) h1'
              have hb := M.betaPos z1 hz1
              simp only [exprVal, pnVal, OFF, nat_add_eq, nat_sub_eq, nat_mul_eq] at hlt1 hs; omega
        have hes' := checkImpose_sound val (M.valZero zN hzN) hle der (edges.get zN) (hok zN hzN) hder
        have hok' : AllEdgesOK val (edges.set zN (edges.get zN ++ resEdges der)) := by
          intro w hw
          rw [vec5_get_set edges zN w _ hzN hw]
          by_cases heq : w = zN
          · subst heq; simp only [↓reduceIte]; exact hes'
          · simp only [heq, ↓reduceIte]; exact hok w hw
        exact ih _ hok' hrest
      | twoNeg st z1 z2 elim bWit der =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', vec5_all_iff] at hmode
        rcases hmode with ⟨⟨⟨⟨⟨⟨⟨hst, hz1b⟩, hz2b⟩, h12b⟩, helim⟩, hb2⟩, hder⟩, hrest⟩
        have hz1 : z1 < 5 := by have := Nat.le_of_ble_eq_true hz1b; omega
        have hz2 : z2 < 5 := by have := Nat.le_of_ble_eq_true hz2b; omega
        have h12 : z1 ≠ z2 := nat_ne_of_beq_false h12b
        have hne := checkStrict_sound atom β val inS Fval B0 B1 B2 pfVal M hok hst
        have hzero := validZero_eval atom β val inS Fval B0 B1 B2 pfVal M hv
        obtain ⟨_, hneg⟩ := M.cancelC (exprVal val cfg pos neg none) hzero hne
        have hsb2 := checkSumGe_sound val (M.valZero z2 hz2) (hok z2 hz2) hb2
        rw [sum_map_append] at hsb2
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, M.valBeta z2 hz2] at hsb2
        have hle : ((Nat.add (exprConstPN cfg pos neg none z1).1 1 : Int) -
            (exprConstPN cfg pos neg none z1).2) +
            ((rowVars cfg pos z1).map (val z1)).sum -
            ((rowVars cfg neg z1).map (val z1)).sum ≤ 0 := by
          have notOther : ∀ z, z < 5 → z ≠ z1 → z ≠ z2 → exprVal val cfg pos neg none z ≥ 0 := by
            intro z hz hne1 hne2
            have hz' := helim z hz
            have hbeq1 : Nat.beq z z1 = false := nat_beq_false hne1
            have hbeq2 : Nat.beq z z2 = false := nat_beq_false hne2
            simp only [hbeq1, hbeq2, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hz'
            have hs := checkSumGe_sound val (M.valZero z hz) (hok z hz) hz'
            simp only [exprVal, pnVal, OFF, nat_add_eq, nat_sub_eq, nat_mul_eq] at hs ⊢; omega
          rcases hneg with ⟨u1, hu1, u2, hu2, hu12, hlt1, hlt2⟩ | ⟨u1, hu1, hlt1⟩
          · by_cases hu1z1 : u1 = z1
            · subst hu1z1; simp only [exprVal, pnVal, nat_add_eq, nat_sub_eq, nat_mul_eq] at hlt1 ⊢; omega
            · by_cases hu2z1 : u2 = z1
              · subst hu2z1; simp only [exprVal, pnVal, nat_add_eq, nat_sub_eq, nat_mul_eq] at hlt2 ⊢; omega
              · exfalso
                by_cases hu1z2 : u1 = z2
                · have hu2z2 : u2 ≠ z2 := fun e => hu12 (hu1z2.trans e.symm)
                  have := notOther u2 hu2 hu2z1 hu2z2; omega
                · have := notOther u1 hu1 hu1z1 hu1z2; omega
          · by_cases hu1z1 : u1 = z1
            · subst hu1z1; have hb := M.betaPos u1 hu1; simp only [exprVal, pnVal, nat_add_eq, nat_sub_eq, nat_mul_eq] at hlt1 ⊢; omega
            · exfalso
              by_cases hu1z2 : u1 = z2
              · subst hu1z2; simp only [exprVal, pnVal, OFF, nat_add_eq, nat_sub_eq, nat_mul_eq] at hlt1 hsb2; omega
              · have := notOther u1 hu1 hu1z1 hu1z2; have hb := M.betaPos u1 hu1; omega
        have hes' := checkImpose_sound val (M.valZero z1 hz1) hle der (edges.get z1) (hok z1 hz1) hder
        have hok' : AllEdgesOK val (edges.set z1 (edges.get z1 ++ resEdges der)) := by
          intro w hw
          rw [vec5_get_set edges z1 w _ hz1 hw]
          by_cases heq : w = z1
          · subst heq; simp only [↓reduceIte]; exact hes'
          · simp only [heq, ↓reduceIte]; exact hok w hw
        exact ih _ hok' hrest

end Soundness
end P20.Chk202
