module

public import P20.Checker.Chk202

@[expose] public section

/-!
# E202N Builder202: Pure Executable Case Builders, Bitmask Ops, and Enumerators

Imports ONLY `Chk202` (zero external dependencies) so that certificate modules
load in < 50ms and prove pure `rfl` theorems.
Every operation uses pure `Nat` arithmetic (`Nat.add/sub/mul/div/mod/beq/ble`)
with zero `BEq` on lists and zero duplicate initial edges.
-/

namespace P20.Builder202
open P20.Chk202

/-! ## 5-bit Atom Masks (`0=a, 1=x, 2=i, 3=j, 4=k`) -/

def bitOf : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | _ => 0

def maskOr (a b : Nat) : Nat :=
  Nat.add (if hasBit a 0 || hasBit b 0 then 1 else 0)
  (Nat.add (if hasBit a 1 || hasBit b 1 then 2 else 0)
  (Nat.add (if hasBit a 2 || hasBit b 2 then 4 else 0)
  (Nat.add (if hasBit a 3 || hasBit b 3 then 8 else 0)
           (if hasBit a 4 || hasBit b 4 then 16 else 0))))

def maskAnd (a b : Nat) : Nat :=
  Nat.add (if hasBit a 0 && hasBit b 0 then 1 else 0)
  (Nat.add (if hasBit a 1 && hasBit b 1 then 2 else 0)
  (Nat.add (if hasBit a 2 && hasBit b 2 then 4 else 0)
  (Nat.add (if hasBit a 3 && hasBit b 3 then 8 else 0)
           (if hasBit a 4 && hasBit b 4 then 16 else 0))))

def maskSub (a b : Nat) : Nat :=
  Nat.add (if hasBit a 0 && !(hasBit b 0) then 1 else 0)
  (Nat.add (if hasBit a 1 && !(hasBit b 1) then 2 else 0)
  (Nat.add (if hasBit a 2 && !(hasBit b 2) then 4 else 0)
  (Nat.add (if hasBit a 3 && !(hasBit b 3) then 8 else 0)
           (if hasBit a 4 && !(hasBit b 4) then 16 else 0))))

def maskSubEq (a b : Nat) : Bool :=
  (!(hasBit a 0) || hasBit b 0) &&
  (!(hasBit a 1) || hasBit b 1) &&
  (!(hasBit a 2) || hasBit b 2) &&
  (!(hasBit a 3) || hasBit b 3) &&
  (!(hasBit a 4) || hasBit b 4)

def bNat (b : Bool) : Nat := if b then 1 else 0

def maskPop (m : Nat) : Nat :=
  Nat.add (bNat (hasBit m 0))
  (Nat.add (bNat (hasBit m 1))
  (Nat.add (bNat (hasBit m 2))
  (Nat.add (bNat (hasBit m 3))
           (bNat (hasBit m 4)))))

def maskSingle (m : Nat) : Option Nat :=
  match m with
  | 1 => some 0
  | 2 => some 1
  | 4 => some 2
  | 8 => some 3
  | 16 => some 4
  | _ => none

def maskPair (m : Nat) : Option (Nat × Nat) :=
  match m with
  | 3 => some (0, 1)
  | 5 => some (0, 2)
  | 6 => some (1, 2)
  | 9 => some (0, 3)
  | 10 => some (1, 3)
  | 12 => some (2, 3)
  | 17 => some (0, 4)
  | 18 => some (1, 4)
  | 20 => some (2, 4)
  | 24 => some (3, 4)
  | _ => none

def maskTriple (m : Nat) : Option (Nat × Nat × Nat) :=
  match m with
  | 7 => some (0, 1, 2)
  | 11 => some (0, 1, 3)
  | 13 => some (0, 2, 3)
  | 14 => some (1, 2, 3)
  | 19 => some (0, 1, 4)
  | 21 => some (0, 2, 4)
  | 22 => some (1, 2, 4)
  | 25 => some (0, 3, 4)
  | 26 => some (1, 3, 4)
  | 28 => some (2, 3, 4)
  | _ => none

/-- 10-bit mask membership (for `splitMask` over cells `0..9`). -/
def hasBit10 (m c : Nat) : Bool :=
  Nat.beq (Nat.mod (Nat.div m (Nat.pow 2 c)) 2) 1

def maskSwapJK (m : Nat) : Nat :=
  Nat.add (if hasBit m 0 then 1 else 0)
  (Nat.add (if hasBit m 1 then 2 else 0)
  (Nat.add (if hasBit m 2 then 4 else 0)
  (Nat.add (if hasBit m 4 then 8 else 0)
           (if hasBit m 3 then 16 else 0))))

/-- Map mask `m` through atom permutation `perm` (`z ↦ perm[z]`). -/
def maskMapPerm (perm : List Nat) (m : Nat) : Nat :=
  let b0 := if hasBit m 0 then bitOf (getAtD perm 0 0) else 0
  let b1 := if hasBit m 1 then bitOf (getAtD perm 1 1) else 0
  let b2 := if hasBit m 2 then bitOf (getAtD perm 2 2) else 0
  let b3 := if hasBit m 3 then bitOf (getAtD perm 3 3) else 0
  let b4 := if hasBit m 4 then bitOf (getAtD perm 4 4) else 0
  maskOr b0 (maskOr b1 (maskOr b2 (maskOr b3 b4)))

/-- Inverse index of atom `h` in `perm` (first `z < 5` with `perm[z] = h`). -/
def invPerm (perm : List Nat) (h : Nat) : Nat :=
  if Nat.beq (getAtD perm 0 9) h then 0
  else if Nat.beq (getAtD perm 1 9) h then 1
  else if Nat.beq (getAtD perm 2 9) h then 2
  else if Nat.beq (getAtD perm 3 9) h then 3
  else 4

/-- Translate a 10-cell word cover (2 layers of 5 cells) by `perm` (mirror of `cbridge.translate`). -/
def translateWords10 (words : List (List Nat)) (perm : List Nat) : List (List Nat) :=
  let cell (off h : Nat) :=
    (getAtD words (Nat.add off (invPerm perm h)) []).map (maskMapPerm perm)
  [ cell 0 0, cell 0 1, cell 0 2, cell 0 3, cell 0 4,
    cell 5 0, cell 5 1, cell 5 2, cell 5 3, cell 5 4 ]

/-- Translate a 10-cell mask list by `perm`. -/
def translateMasks10 (ms : List Nat) (perm : List Nat) : List Nat :=
  let cell (off h : Nat) := maskMapPerm perm (getAtD ms (Nat.add off (invPerm perm h)) 0)
  [ cell 0 0, cell 0 1, cell 0 2, cell 0 3, cell 0 4,
    cell 5 0, cell 5 1, cell 5 2, cell 5 3, cell 5 4 ]

/-- Union of all word masks in a cell. -/
def wordsUnion : List Nat → Nat
  | [] => 0
  | w :: ws => maskOr w (wordsUnion ws)

/-- Set element `idx` of a list to `val`. -/
def setAt {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: setAt xs n v

/-- Update element `idx` of a `List Nat` by `f`. -/
def updAt : List Nat → Nat → (Nat → Nat) → List Nat
  | [], _, _ => []
  | x :: xs, 0, f => f x :: xs
  | x :: xs, n + 1, f => x :: updAt xs n f

/-! ## Minimal 3-Support Covers & `E93-D` Critical Filter -/

/-- The 8 canonical minimal covers of a 3-atom mask `{u, v, w}`. -/
def covers3 (m : Nat) : List (List Nat) :=
  match maskTriple m with
  | some (u, v, w) =>
    let bu := bitOf u; let bv := bitOf v; let bw := bitOf w
    let buv := Nat.add bu bv; let buw := Nat.add bu bw; let bvw := Nat.add bv bw
    [ [m],
      [bu, bvw], [bv, buw], [bw, buv],
      [buv, buw], [buv, bvw], [buw, bvw],
      [bu, bv, bw] ]
  | none => [[m]]

/-- `E93-D` critical filter on a 10-cell table + splitMask + cover (mirror of `E102.critical_ok`). -/
def criticalOk (tab : List Nat) (splitMask : Nat) (words : List (List Nat)) : Bool :=
  let initLower : List Nat := [1, 6, 4, 8, 16] -- lower[z] = {z}, lower[x] |= {i}
  let lower := (List.range 10).foldl (fun acc c =>
    let w := getAtD tab c 0
    let acc1 :=
      match maskSingle w with
      | some z =>
        let addM := maskOr (bitOf (Nat.mod c 5)) (getAtD tab (Nat.add (Nat.mul (Nat.div c 5) 5) z) 0)
        updAt acc z (fun cur => maskOr cur addM)
      | none => acc
    if hasBit10 splitMask c then
      match maskPair w with
      | some (u, v) =>
        updAt (updAt acc1 u (fun cur => maskOr cur w)) v (fun cur => maskOr cur w)
      | none => acc1
    else acc1) initLower
  (List.range 10).all fun c =>
    let w := getAtD tab c 0
    if Nat.beq (maskPop w) 3 then
      let poss :=
        Nat.add (if hasBit w 0 && maskSubEq (getAtD lower 0 0) w then 1 else 0)
        (Nat.add (if hasBit w 1 && maskSubEq (getAtD lower 1 0) w then 2 else 0)
        (Nat.add (if hasBit w 2 && maskSubEq (getAtD lower 2 0) w then 4 else 0)
        (Nat.add (if hasBit w 3 && maskSubEq (getAtD lower 3 0) w then 8 else 0)
                 (if hasBit w 4 && maskSubEq (getAtD lower 4 0) w then 16 else 0))))
      let ws := getAtD words c []
      ws.all (fun u => !(Nat.beq (maskPop u) 1) || maskSubEq u poss) &&
      (let rec pairOk : List Nat → Bool
        | [] => true
        | u :: rest =>
          rest.all (fun v =>
            let symDiff := maskOr (maskSub u v) (maskSub v u)
            !(Nat.beq (maskAnd poss symDiff) 0)) && pairOk rest
       pairOk ws)
    else true

/-! ## Unified 1-Colour Support & Graph Builder (`U3-Mid`, `U3-Thin`, `E102`, `E99-M`) -/

/-- Layer specifications for 1-colour low (`isMid = false`) and midpoint (`isMid = true`). -/
def layersSingle (isMid : Bool) : List LayerSpec :=
  if isMid then
    -- B0 = m, B1 = 0, B2 = 0, F = 2m
    [ ⟨65, 64, 64, 64, 64⟩,  -- L0: m
      ⟨65, 64, 64, 64, 64⟩,  -- L1: m
      ⟨65, 64, 64, 65, 63⟩,  -- L2: r = m + a - i
      ⟨65, 64, 64, 63, 65⟩ ] -- L3: s = m - a + i
  else
    -- B0 = F, B1 = p, B2 = 0, F = B0
    [ ⟨64, 65, 64, 64, 64⟩,  -- L0: p
      ⟨65, 63, 64, 64, 64⟩,  -- L1: q = F - p
      ⟨64, 65, 64, 65, 63⟩,  -- L2: r = p + a - i
      ⟨65, 63, 64, 63, 65⟩ ] -- L3: s = q - a + i

def fVecSingle (isMid : Bool) : Nat × Nat × Nat :=
  if isMid then (66, 64, 64) else (65, 64, 64)

/-- Compute 20-cell `(lo, hi)` masks via transfer + `r+i=p+a`, `s+a=q+i` + `NoCross`.
    Matches `E102.support(table, words, broad)` bit-for-bit. -/
def computeSupport20 (tab : List Nat) (words : List (List Nat)) (broad : Bool) :
    List Nat × List Nat :=
  let initHiTop : List Nat := [30, 29, 27, 23, 15, 30, 29, 27, 23, 15]
  let lo0 := tab ++ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let hi0 := tab ++ initHiTop
  -- 1. Transfer from layers 0,1 to layers 2,3
  let (lo1, hi1) := (List.range 10).foldl (fun (st : List Nat × List Nat) c =>
    let w := getAtD tab c 0
    let src := if Nat.ble c 4 then 2 else 0
    let dst := if Nat.ble c 4 then 0 else 2
    let dstIdx := Nat.add c 10
    let hi' := if !(hasBit w src) then updAt st.2 dstIdx (fun m => maskSub m (bitOf dst)) else st.2
    let lo' := (getAtD words c []).foldl (fun acc pos =>
      if hasBit pos src then
        let add1 := maskOr (bitOf dst) (maskSub pos (bitOf src))
        let add2 := if Nat.beq (maskPop pos) 1 && !(broad && Nat.beq (maskPop w) 3)
                    then maskOr add1 (bitOf src) else add1
        updAt acc dstIdx (fun m => maskOr m add2)
      else acc) st.1
    (lo', hi')) (lo0, hi0)
  -- 2. Equalities: cell 12 == cell 0 (r+i = p+a), cell 15 == cell 7 (s+a = q+i)
  let lo2 := updAt (updAt lo1 12 (fun m => maskOr m (getAtD lo1 0 0))) 15 (fun m => maskOr m (getAtD lo1 7 0))
  let hi2 := updAt (updAt hi1 12 (fun m => maskAnd m (getAtD hi1 0 0))) 15 (fun m => maskAnd m (getAtD hi1 7 0))
  -- 3. NoCross reflection across layers 2 <-> 3
  let hi3 := (List.range 10).foldl (fun acc k =>
    let c := Nat.add 10 k
    let lm := getAtD lo2 c 0
    let inpBit := bitOf (Nat.mod c 5)
    let oppBase := if Nat.ble c 14 then 15 else 10
    let stepZ (hacc : List Nat) (z : Nat) :=
      if hasBit lm z then updAt hacc (Nat.add oppBase z) (fun m => maskSub m inpBit) else hacc
    stepZ (stepZ (stepZ (stepZ (stepZ acc 0) 1) 2) 3) 4) hi2
  (lo2, hi3)

def supportBad (lo hi : List Nat) : Bool :=
  (List.range 20).any fun c =>
    let u := getAtD hi c 0
    let l := getAtD lo c 0
    Nat.beq u 0 || !(maskSubEq l u)

/-- Compute 10-cell transferred `(lo, hi)` bounds for `cbridge.fits` (cells `10..19` of `computeSupport20`). -/
def transfer10 (words : List (List Nat)) : List Nat × List Nat :=
  let tab := words.map wordsUnion
  let (lo20, hi20) := computeSupport20 tab words false
  (lo20.drop 10, hi20.drop 10)

/-- Build the raw `(cell, requiredMask)` row list for 1-colour cases (`stage`: `0=C, 1=D, 2=F`). -/
def singleRawRows (words : List (List Nat)) (stage : Nat) (isMid : Bool) : List (Nat × Nat) :=
  let nCells := if isMid then 5 else 10
  let base := (List.range nCells).foldr (fun c acc =>
    (getAtD words c []).map (fun w => (c, w)) ++ acc) []
  if Nat.beq stage 2 then
    base ++ [(10, 0), (11, 0), (13, 0), (14, 0), (16, 0), (17, 0), (18, 0), (19, 0)]
  else base

/-- Single-pass scan of `lo, hi` (`0..19`) collecting `kPure, bLo, inXY, ls0, ls1, ls2, ls3` for axis `z`. -/
def scanSingleAxis (lo hi : List Nat) (z : Nat) :
    List Nat → Nat → Nat → Nat → Bool → Nat → Nat → Nat → Nat →
    (Nat × Nat × Bool × Nat × Nat × Nat × Nat)
  | [], _, kP, bL, xy, l0, l1, l2, l3 => (kP, bL, xy, l0, l1, l2, l3)
  | hc :: rest, c, kP, bL, xy, l0, l1, l2, l3 =>
    match maskSingle hc with
    | some z' =>
      if Nat.beq z' z then
        let inpB := bitOf (Nat.mod c 5)
        let lay := Nat.div c 5
        let kP' := maskOr kP inpB
        let bL' := maskOr bL (getAtD lo (Nat.add (Nat.mul lay 5) z) 0)
        let xy' := xy || Nat.ble c 9
        let l0' := if Nat.beq lay 0 then maskOr l0 inpB else l0
        let l1' := if Nat.beq lay 1 then maskOr l1 inpB else l1
        let l2' := if Nat.beq lay 2 then maskOr l2 inpB else l2
        let l3' := if Nat.beq lay 3 then maskOr l3 inpB else l3
        scanSingleAxis lo hi z rest (Nat.add c 1) kP' bL' xy' l0' l1' l2' l3'
      else scanSingleAxis lo hi z rest (Nat.add c 1) kP bL xy l0 l1 l2 l3
    | none => scanSingleAxis lo hi z rest (Nat.add c 1) kP bL xy l0 l1 l2 l3

def scanSplitK (hi : List Nat) (splitMask z : Nat) : List Nat → Nat → Nat → Nat
  | [], _, k => k
  | hc :: rest, c, k =>
    if Nat.ble 10 c then k
    else
      let k' :=
        if hasBit10 splitMask c then
          match maskPair hc with
          | some (u, v) =>
            if Nat.beq u z then maskOr k (bitOf v)
            else if Nat.beq v z then maskOr k (bitOf u)
            else k
          | none => k
        else k
      scanSplitK hi splitMask z rest (Nat.add c 1) k'

/-- Build per-axis `(rowVarIds, initEdges)` for a 1-colour system (single-pass, deduplicated edges). -/
def buildSingleAxis (lo hi : List Nat) (splitMask stage : Nat) (rawRows : List (Nat × Nat))
    (z : Nat) : List Nat × List Edge :=
  match scanSingleAxis lo hi z hi 0 0 0 false 0 0 0 0 with
  | (kFromPure, bLo, inXY, l0, l1, l2, l3) =>
    let kMask := if Nat.beq splitMask 0 then kFromPure else scanSplitK hi splitMask z hi 0 kFromPure
    let bMask := maskOr (maskOr (bitOf z) kMask) bLo
    let kPop := maskPop kMask
    let initEs : List Edge := [⟨BETA, ZERO, Nat.add OFF 1⟩]
    let rec go : List (Nat × Nat) → Nat → List Nat → List Edge → List Nat × List Edge
      | [], _, varsRev, esRev => (varsRev.reverse, esRev.reverse)
      | (c, req) :: rest, nxt, varsRev, esRev =>
        let hc := getAtD hi c 0
        let relaxed := Nat.ble 10 c || (Nat.beq stage 0 && Nat.beq (maskPop hc) 3)
        let avail := if relaxed then hc else req
        if !(hasBit avail z) then
          go rest nxt (ZERO :: varsRev) esRev
        else
          let u := nxt
          let isAvailOne := Nat.beq (maskPop avail) 1
          let minV := if isAvailOne then 2 else if hasBit req z then 1 else 0
          let e1 := ⟨u, ZERO, Nat.add OFF minV⟩ :: esRev
          let isSingleC := match maskSingle hc with | some _ => true | none => false
          let e2 :=
            if isAvailOne then
              if isSingleC then ⟨BETA, u, OFF⟩ :: ⟨u, BETA, OFF⟩ :: e1
              else ⟨BETA, u, Nat.sub OFF 1⟩ :: ⟨u, BETA, Nat.add OFF 1⟩ :: e1
            else e1
          let layer := Nat.div c 5
          let inp := Nat.mod c 5
          let lsM := match layer with | 0 => l0 | 1 => l1 | 2 => l2 | _ => l3
          let sameLayerSingle := !(Nat.beq (maskSub lsM (bitOf inp)) 0)
          let missK := !(maskSubEq kMask hc)
          let distinct :=
            (Nat.ble c 9 && !isSingleC) ||
            (Nat.ble 10 c && inXY) ||
            (Nat.beq kPop 2 && !(hasBit kMask inp))
          let missB := !(maskSubEq bMask hc) || (inXY && Nat.beq (maskPop hc) 2)
          let e3 :=
            if sameLayerSingle || (missK && distinct) then ⟨BETA, u, Nat.add OFF 1⟩ :: e2
            else if missK || missB then ⟨BETA, u, OFF⟩ :: e2
            else e2
          let moving := if Nat.beq layer 0 || Nat.beq layer 3 then 2 else 0
          let targetIdx := if Nat.ble c 9 then Nat.add c 10 else Nat.sub c 10
          let target := getAtD hi targetIdx 0
          let singleIsMoving := match maskSingle hc with | some z' => Nat.beq z' moving | none => false
          let e4 :=
            if !(Nat.beq z moving) && !(hasBit target z) && (hasBit req moving || singleIsMoving) then
              ⟨ZERO, u, OFF⟩ :: e3
            else if Nat.beq z moving && !(hasBit target z) then
              ⟨ZERO, u, Nat.sub OFF 1⟩ :: e3
            else e3
          go rest (Nat.add nxt 1) (u :: varsRev) e4
    go rawRows 2 [] initEs

/-- Assemble `RowSpec` list from `rawRows` and 5 per-axis variable lists. -/
def zipRows5 : List (Nat × Nat) → List Nat → List Nat → List Nat → List Nat → List Nat → List RowSpec
  | (c, _) :: rs, v0 :: r0, v1 :: r1, v2 :: r2, v3 :: r3, v4 :: r4 =>
    ⟨Nat.div c 5, Nat.mod c 5, ⟨v0, v1, v2, v3, v4⟩⟩ :: zipRows5 rs r0 r1 r2 r3 r4
  | _, _, _, _, _, _ => []

/-- Build `(CaseCfg, Vec5 (List Edge))` for any 1-colour case (`U3-Mid`, `U3-Thin`, `E102`, `E99-M`). -/
def buildSingle (tab : List Nat) (splitMask : Nat) (words : List (List Nat))
    (stage : Nat) (isMid : Bool) : Bool × CaseCfg × Vec5 (List Edge) :=
  match computeSupport20 tab words (Nat.beq stage 0) with
  | (lo, hi) =>
    if supportBad lo hi then
      (true, ⟨[], (64, 64, 64), [], []⟩, ⟨[], [], [], [], []⟩)
    else
      let raw := singleRawRows words stage isMid
      match buildSingleAxis lo hi splitMask stage raw 0,
            buildSingleAxis lo hi splitMask stage raw 1,
            buildSingleAxis lo hi splitMask stage raw 2,
            buildSingleAxis lo hi splitMask stage raw 3,
            buildSingleAxis lo hi splitMask stage raw 4 with
      | (v0, e0), (v1, e1), (v2, e2), (v3, e3), (v4, e4) =>
        let cfg : CaseCfg := ⟨layersSingle isMid, fVecSingle isMid, hi, zipRows5 raw v0 v1 v2 v3 v4⟩
        (false, cfg, ⟨e0, e1, e2, e3, e4⟩)

/-- Top-level pure-`Nat` certificate check for a 1-colour case. -/
def checkSingleCase (tab : List Nat) (splitMask : Nat) (words : List (List Nat))
    (stage : Nat) (isMid : Bool) (trace : List Step) : Bool :=
  match buildSingle tab splitMask words stage isMid with
  | (true, _, _) => true
  | (false, cfg, edges) => checkTrace cfg edges trace

/-! ## Unified 2-Colour Pair & Tail Builder (`E99-NN`, `E99-MN`, `E99-T`) -/

def layersPair (isMid sameEdge : Bool) : List LayerSpec :=
  if sameEdge then
    if isMid then
      -- B0 = m, B1 = 0, B2 = u, F = 2m
      [ ⟨65, 64, 64, 64, 64⟩,  -- L0: m
        ⟨65, 64, 64, 64, 64⟩,  -- L1: m
        ⟨65, 64, 64, 65, 63⟩,  -- L2: r = m + a - i
        ⟨65, 64, 64, 63, 65⟩,  -- L3: s = m - a + i
        ⟨64, 64, 65, 64, 64⟩,  -- L4: u (3rd colour for E99-T)
        ⟨66, 64, 63, 64, 64⟩ ] -- L5: 2m - u
    else
      -- B0 = F, B1 = p, B2 = u, F = B0
      [ ⟨64, 65, 64, 64, 64⟩,  -- L0: p
        ⟨65, 63, 64, 64, 64⟩,  -- L1: q = F - p
        ⟨64, 65, 64, 65, 63⟩,  -- L2: r = p + a - i
        ⟨65, 63, 64, 63, 65⟩,  -- L3: s = q - a + i
        ⟨64, 64, 65, 64, 64⟩,  -- L4: u (3rd colour for E99-T)
        ⟨65, 64, 63, 64, 64⟩ ] -- L5: F - u
  else
    if isMid then
      -- B0 = m, B1 = 0, B2 = u, F = 2m
      [ ⟨65, 64, 64, 64, 64⟩,  -- L0: m
        ⟨65, 64, 64, 64, 64⟩,  -- L1: m
        ⟨64, 64, 65, 64, 64⟩,  -- L2: u (2nd colour)
        ⟨66, 64, 63, 64, 64⟩ ] -- L3: 2m - u
    else
      -- B0 = F, B1 = p, B2 = u, F = B0
      [ ⟨64, 65, 64, 64, 64⟩,  -- L0: p
        ⟨65, 63, 64, 64, 64⟩,  -- L1: q = F - p
        ⟨64, 64, 65, 64, 64⟩,  -- L2: u (2nd colour)
        ⟨65, 64, 63, 64, 64⟩ ] -- L3: F - u

def fVecPair (isMid : Bool) : Nat × Nat × Nat :=
  if isMid then (66, 64, 64) else (65, 64, 64)

/-- Build the 20-cell (or 30-cell for `extra = some (cEx, tEx)`) `hiMask` and raw rows for a pair. -/
def pairHiMask (words20 : List (List Nat)) (extra : Option (Nat × Nat)) : List Nat :=
  let h20 := words20.map wordsUnion
  match extra with
  | none => h20
  | some (cEx, tEx) =>
    let exTop := setAt [30, 29, 27, 23, 15] tEx (bitOf cEx)
    let exBot := updAt [30, 29, 27, 23, 15] cEx (fun m => maskSub m (bitOf tEx))
    h20 ++ exTop ++ exBot

def pairRawRows (words20 : List (List Nat)) (extra : Option (Nat × Nat)) : List (Nat × Nat) :=
  let base := (List.range 20).foldr (fun c acc =>
    (getAtD words20 c []).map (fun w => (c, w)) ++ acc) []
  match extra with
  | none => base
  | some (cEx, tEx) => base ++ [(Nat.add 20 tEx, bitOf cEx)]

/-- Build per-axis `(rowVarIds, initEdges)` for a 2-colour pair or tail system (deduplicated edges). -/
def buildPairAxis (words20 : List (List Nat)) (hi : List Nat) (extra : Option (Nat × Nat))
    (rawRows : List (Nat × Nat)) (z : Nat) : List Nat × List Edge :=
  let kPure := (List.range 20).foldl (fun acc j =>
    match maskSingle (getAtD hi j 0) with
    | some z' => if Nat.beq z' z then maskOr acc (bitOf (Nat.mod j 5)) else acc
    | none => acc) 0
  let kMask :=
    match extra with
    | some (cEx, tEx) => if Nat.beq cEx z then maskOr kPure (bitOf tEx) else kPure
    | none => kPure
  let bFromPure := (List.range 20).foldl (fun acc j =>
    match maskSingle (getAtD hi j 0) with
    | some z' =>
      if Nat.beq z' z then maskOr acc (getAtD hi (Nat.add (Nat.mul (Nat.div j 5) 5) z) 0) else acc
    | none => acc) (maskOr (bitOf z) kPure)
  let bMask := (List.range 20).foldl (fun acc j =>
    let hj := getAtD hi j 0
    if Nat.ble 2 (getAtD words20 j []).length && Nat.beq (maskPop hj) 2 && hasBit hj z then
      maskOr acc hj
    else acc) bFromPure
  let active := (List.range 20).any fun j =>
    match maskSingle (getAtD hi j 0) with
    | some z' => Nat.beq z' z
    | none => false
  let initEs : List Edge := [⟨BETA, ZERO, Nat.add OFF 1⟩]
  let rec go : List (Nat × Nat) → Nat → List Nat → List Edge → List Nat × List Edge
    | [], _, varsRev, esRev => (varsRev.reverse, esRev.reverse)
    | (c, w) :: rest, nxt, varsRev, esRev =>
      if !(hasBit w z) then
        go rest nxt (ZERO :: varsRev) esRev
      else
        let u := nxt
        let hc := getAtD hi c 0
        if Nat.beq (maskPop hc) 1 then
          let e := ⟨BETA, u, OFF⟩ :: ⟨u, BETA, OFF⟩ :: ⟨u, ZERO, Nat.add OFF 2⟩ :: esRev
          go rest (Nat.add nxt 1) (u :: varsRev) e
        else
          let isSingleW := Nat.beq (maskPop w) 1
          let minV := if isSingleW then 2 else 1
          let e1 := ⟨u, ZERO, Nat.add OFF minV⟩ :: esRev
          let e2 := if isSingleW then ⟨BETA, u, Nat.sub OFF 1⟩ :: ⟨u, BETA, Nat.add OFF 1⟩ :: e1 else e1
          let layer := Nat.div c 5
          let sameLayerPure :=
            Nat.ble c 19 &&
            (List.range 5).any fun h =>
              let j := Nat.add (Nat.mul layer 5) h
              !(Nat.beq j c) &&
              match maskSingle (getAtD hi j 0) with
              | some z' => Nat.beq z' z
              | none => false
          let missK := !(maskSubEq kMask hc)
          let missB := !(maskSubEq bMask hc) || (active && Nat.beq (maskPop hc) 2)
          let e3 :=
            if missK || sameLayerPure then ⟨BETA, u, Nat.add OFF 1⟩ :: e2
            else if missB then ⟨BETA, u, OFF⟩ :: e2
            else e2
          go rest (Nat.add nxt 1) (u :: varsRev) e3
  go rawRows 2 [] initEs

/-- Build `(CaseCfg, Vec5 (List Edge))` for any 2-colour pair or tail (`E99-NN`, `E99-MN`, `E99-T`). -/
def buildPair (wordsA wordsB : List (List Nat)) (perm : List Nat)
    (isMid sameEdge : Bool) (extra : Option (Nat × Nat)) : CaseCfg × Vec5 (List Edge) :=
  let words20 := wordsA ++ translateWords10 wordsB perm
  let hi := pairHiMask words20 extra
  let raw := pairRawRows words20 extra
  let (v0, e0) := buildPairAxis words20 hi extra raw 0
  let (v1, e1) := buildPairAxis words20 hi extra raw 1
  let (v2, e2) := buildPairAxis words20 hi extra raw 2
  let (v3, e3) := buildPairAxis words20 hi extra raw 3
  let (v4, e4) := buildPairAxis words20 hi extra raw 4
  let cfg : CaseCfg := ⟨layersPair isMid sameEdge, fVecPair isMid, hi, zipRows5 raw v0 v1 v2 v3 v4⟩
  (cfg, ⟨e0, e1, e2, e3, e4⟩)

/-- Top-level pure-`Nat` certificate check for a 2-colour pair or tail case. -/
def checkPairCase (wordsA wordsB : List (List Nat)) (perm : List Nat)
    (isMid sameEdge : Bool) (extra : Option (Nat × Nat)) (trace : List Step) : Bool :=
  let (cfg, edges) := buildPair wordsA wordsB perm isMid sameEdge extra
  checkTrace cfg edges trace

/-! ## Pair Compatibility Filter (`cbridge.fits` mirror) -/

def colsMask (words : List (List Nat)) : Nat :=
  words.foldl (fun acc ws =>
    let u := wordsUnion ws
    if Nat.beq (maskPop u) 1 then maskOr acc u else acc) 0

def hasSplit2 (words : List (List Nat)) : Bool :=
  words.any fun ws => Nat.ble 2 ws.length && Nat.beq (maskPop (wordsUnion ws)) 2

def matchesBounds (lo hi target : List Nat) : Bool :=
  (List.range 10).all fun c =>
    let s := getAtD target c 0
    maskSubEq (getAtD lo c 0) s && maskSubEq s (getAtD hi c 0)

/-- Exact pure-`Nat` mirror of `E93/checks/cbridge.py`'s `fits(a, b, perm)`. -/
def fitsPair (wordsA wordsB : List (List Nat)) (perm : List Nat) : Bool :=
  let (lLo, lHi) := transfer10 wordsA
  let (rLo0, rHi0) := transfer10 wordsB
  let rLo := translateMasks10 rLo0 perm
  let rHi := translateMasks10 rHi0 perm
  let bTr := translateWords10 wordsB perm
  if Nat.beq (getAtD perm 1 9) 1 then
    -- Same-edge case (`perm[1] == x`): direct cross-match
    matchesBounds rLo rHi (wordsA.map wordsUnion) &&
    matchesBounds lLo lHi (bTr.map wordsUnion)
  else
    -- Disjoint-edge case: no 2-splits, unique 5th column `t`, compatible shared neighbour
    if hasSplit2 wordsA || hasSplit2 wordsB then false
    else
      let used := maskOr (colsMask wordsA) (colsMask bTr)
      let tMask := maskSub 31 used
      match maskSingle tMask with
      | none => false
      | some t =>
        let allowed := maskOr (bitOf t) (maskOr 2 (bitOf (getAtD perm 1 0)))
        let checkShift (sh : Nat) : Bool :=
          let pairs := (List.range 10).map fun c =>
            let c2 := Nat.mod (Nat.add c sh) 10
            (maskOr (getAtD lLo c 0) (getAtD rLo c2 0),
             maskAnd (getAtD lHi c 0) (getAtD rHi c2 0))
          let okAll := pairs.all fun (l, h) =>
            !(Nat.beq h 0) && maskSubEq l h &&
            (Nat.ble 2 (maskPop h) || maskSubEq h allowed)
          let hasT := pairs.any fun (l, h) =>
            maskSubEq l tMask && maskSubEq tMask h
          let sumH := pairs.foldl (fun acc (_, h) => Nat.add acc (maskPop h)) 0
          let sumEx := pairs.foldl (fun acc (l, _) => Nat.add acc (Nat.sub (maskPop l) 2)) 0
          okAll && hasT && Nat.ble 16 sumH && Nat.ble sumEx 1
        checkShift 0 || checkShift 5

end P20.Builder202
