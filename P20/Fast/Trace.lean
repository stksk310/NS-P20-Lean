module

public import P20.Checker.Builder202

@[expose] public section

/-!
# Faster evaluation of the trace checker

`traceK cfg tr es` tests the same conditions as `checkTrace cfg es tr`, but it is written directly with
recursors, looks every list entry up once and uses bit operations on numbers, so that the kernel
evaluates it several times faster.  `P20.Fast.TraceSound` proves that `traceK = true` implies
`checkTrace = true`; nothing else about these functions is used.
-/
noncomputable section

namespace P20.Fast202
open P20.Chk202 P20.Builder202

local notation:35 a:36 " &&' " b:35 => Bool.rec (motive := fun _ => Bool) false b a
local notation:30 a:31 " ||' " b:30 => Bool.rec (motive := fun _ => Bool) b true a

def getK {α : Type} (xs : List α) : Nat → Option α :=
  List.rec (motive := fun _ => Nat → Option α) (fun _ => none)
    (fun x _ ih n => Nat.rec (motive := fun _ => Option α) (some x) (fun k _ => ih k) n) xs
def appK {α : Type} (xs ys : List α) : List α :=
  List.rec (motive := fun _ => List α) ys (fun x _ ih => x :: ih) xs
def allK {α : Type} (f : α → Bool) (xs : List α) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => f x &&' ih) xs
def anyK {α : Type} (f : α → Bool) (xs : List α) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => f x ||' ih) xs
def mapK {α β : Type} (f : α → β) (xs : List α) : List β :=
  List.rec (motive := fun _ => List β) [] (fun x _ ih => f x :: ih) xs
def addK {α : Type} (f : α → Nat) (xs : List α) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x _ ih => Nat.add (f x) ih) xs
def lenK {α : Type} (xs : List α) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) xs

def walkC (es : List Edge) (path : List Nat) : Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool)
    (fun cur acc cnt k => k cur acc cnt)
    (fun ei _ ih cur acc cnt k =>
      Option.rec (motive := fun _ => Bool) false
        (fun e => Nat.beq e.u cur &&' ih e.v (Nat.add acc e.w) (Nat.succ cnt) k) (getK es ei)) path

/-- iterate over the witness permutation; missing entries of `us`/`neg` are `ZERO` -/
def sumC (es : List Edge) (neg : List Nat) (k : Nat → Nat → Bool) (perm : List Nat) :
    List Nat → List (List Nat) → Nat → Nat → Bool :=
  List.rec (motive := fun _ => List Nat → List (List Nat) → Nat → Nat → Bool)
    (fun _ paths acc cnt => List.rec (motive := fun _ => Bool) (k acc cnt) (fun _ _ _ => false) paths)
    (fun pi _ ih us paths acc cnt =>
      List.rec (motive := fun _ => Bool) false
        (fun path rest _ =>
          walkC es path (List.rec (motive := fun _ => Nat) 0 (fun u _ _ => u) us) acc cnt
            (fun cur acc' cnt' =>
              Nat.beq cur (Option.rec (motive := fun _ => Nat) 0 (fun v => v) (getK neg pi)) &&'
              ih (List.rec (motive := fun _ => List Nat) [] (fun _ t _ => t) us) rest acc' cnt')) paths) perm

def permK (n : Nat) (perm : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) (Nat.beq n 0)
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq n 1 &&' Nat.beq a 0)
      (fun b t' _ => List.rec (motive := fun _ => Bool)
        (Nat.beq n 2 &&' ((Nat.beq a 0 &&' Nat.beq b 1) ||' (Nat.beq a 1 &&' Nat.beq b 0)))
        (fun _ _ _ => isPerm n perm &&' allK (fun p => Nat.ble (Nat.succ p) n) perm) t') t) perm

/-- `n` is the longer of the two lengths -/
def sumGeK (es : List Edge) (n cP cN : Nat) (pos neg : List Nat) (dOff : Nat) (wit : SumWit) : Bool :=
  permK n wit.perm &&'
  sumC es neg (fun acc cnt => Nat.ble (Nat.add (Nat.add dOff cN) (Nat.mul 64 cnt)) acc) wit.perm pos wit.paths
    (Nat.add 64 cP) 0

def maxK (a b : Nat) : Nat := Bool.rec (motive := fun _ => Nat) a b (Nat.ble a b)

/-- look up the rows once; `false` if a row is missing -/
def rowsC (rows : List RowSpec) (rs : List Nat) : (List RowSpec → Bool) → Bool :=
  List.rec (motive := fun _ => (List RowSpec → Bool) → Bool) (fun k => k [])
    (fun r _ ih k => Option.rec (motive := fun _ => Bool) false
      (fun row => ih (fun l => k (row :: l))) (getK rows r)) rs

def pfC (ls : List LayerSpec) (rs : List RowSpec) : Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool)
    (fun a b c n k => k a b c n)
    (fun row _ ih a b c n k => Option.rec (motive := fun _ => Bool) false
      (fun L => ih (Nat.add a L.pf0) (Nat.add b L.pf1) (Nat.add c L.pf2) (Nat.succ n) k) (getK ls row.layer)) rs

def eqDiffK (p0 p1 p2 kp n0 n1 n2 kn g0 g1 g2 : Nat) : Bool :=
  Nat.beq (Nat.add p0 (Nat.mul 64 (Nat.succ kn))) (Nat.add (Nat.add n0 g0) (Nat.mul 64 kp)) &&'
  Nat.beq (Nat.add p1 (Nat.mul 64 (Nat.succ kn))) (Nat.add (Nat.add n1 g1) (Nat.mul 64 kp)) &&'
  Nat.beq (Nat.add p2 (Nat.mul 64 (Nat.succ kn))) (Nat.add (Nat.add n2 g2) (Nat.mul 64 kp))

def eqSameK (p0 p1 p2 kp n0 n1 n2 kn : Nat) : Bool :=
  Nat.beq (Nat.add p0 (Nat.mul 64 kn)) (Nat.add n0 (Nat.mul 64 kp)) &&'
  Nat.beq (Nat.add p1 (Nat.mul 64 kn)) (Nat.add n1 (Nat.mul 64 kp)) &&'
  Nat.beq (Nat.add p2 (Nat.mul 64 kn)) (Nat.add n2 (Nat.mul 64 kp))

def layN (ls : List LayerSpec) (row : RowSpec) (f : LayerSpec → Nat) : Nat :=
  Option.rec (motive := fun _ => Nat) 0 f (getK ls row.layer)

/-- number of rows with input `z` -/
def inpN (z : Nat) (rs : List RowSpec) : Nat :=
  addK (fun r => Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq z r.inp)) rs

/-- the constants `(P, N)` of a side on an axis; `o` is the layer offset of the axis (`none`: no offset) -/
def cP0 (rs : List RowSpec) : Nat := Nat.mul 64 (lenK rs)
def cN0 (ls : List LayerSpec) (z : Nat) (f : LayerSpec → Nat) (rs : List RowSpec) : Nat :=
  Nat.add (inpN z rs) (addK (fun r => layN ls r f) rs)

/-- adjustment: `h` positive, `zF` negative, `L` the layer -/
structure AdjK where
  h : Nat
  zF : Nat
  d0 : Nat
  d2 : Nat
  on : Nat   -- 64 if present, else 0

def b1 (a b : Nat) : Nat := Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq a b)

/-- one axis with a layer offset (`z = 0, 2`) -/
def axOff (ls : List LayerSpec) (ps ns : List RowSpec) (kp kn z : Nat) (f : LayerSpec → Nat)
    (aP aN : Nat) (k : Nat → Nat → Bool) : Bool :=
  k (Nat.add (Nat.add (Nat.mul 64 kp) (cN0 ls z f ns)) aP) (Nat.add (Nat.add (cN0 ls z f ps) (Nat.mul 64 kn)) aN)
def axPl (ps ns : List RowSpec) (z aP aN : Nat) (k : Nat → Nat → Bool) : Bool :=
  k (Nat.add (inpN z ns) aP) (Nat.add (inpN z ps) aN)

def validOutK (cfg : CaseCfg) (ps ns : List RowSpec) (adj : Option (Nat × Nat × Nat))
    (k : AdjK → Bool) : Bool :=
  pfC cfg.layers ps 0 0 0 0 fun p0 p1 p2 kp => pfC cfg.layers ns 0 0 0 0 fun n0 n1 n2 kn =>
    Option.rec (motive := fun _ => Bool)
      ((eqDiffK p0 p1 p2 kp n0 n1 n2 kn cfg.fVec.1 cfg.fVec.2.1 cfg.fVec.2.2 ||'
        anyK (fun L => eqDiffK p0 p1 p2 kp n0 n1 n2 kn L.pf0 L.pf1 L.pf2 &&' Nat.beq L.d0 64 &&' Nat.beq L.d2 64)
          cfg.layers) &&' k ⟨5, 5, 0, 0, 0⟩)
      (fun a => Prod.rec (motive := fun _ => Bool) (fun h b => Prod.rec (motive := fun _ => Bool) (fun zF t =>
        Option.rec (motive := fun _ => Bool) false (fun L =>
          Nat.ble h 4 &&' Nat.ble zF 4 &&' (Bool.rec (motive := fun _ => Bool) true false (Nat.beq h zF)) &&'
          eqDiffK p0 p1 p2 kp n0 n1 n2 kn L.pf0 L.pf1 L.pf2 &&'
          (Bool.rec (motive := fun _ => Bool) true false
            (Nat.beq (Nat.land (Nat.shiftRight (Option.rec (motive := fun _ => Nat) 31 (fun v => v)
              (getK cfg.hiMask (Nat.add (Nat.mul 5 t) h))) zF) 1) 1)) &&'
          k ⟨h, zF, L.d0, L.d2, 64⟩) (getK cfg.layers t)) b) a) adj

def edgeApp (v : Nat) (es : List Edge) (added : List SignedEdge) : List Edge :=
  appK es (mapK (fun se => ⟨v, se.target, se.w⟩) added)

/-- `sumLowerSkip` -/
def lowC (es : List Edge) (skip : Option Nat) (k : Nat → Nat → Bool) (us : List Nat) :
    Nat → List (List Nat) → Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → List (List Nat) → Nat → Nat → Bool)
    (fun _ paths acc cnt => List.rec (motive := fun _ => Bool) (k acc cnt) (fun _ _ _ => false) paths)
    (fun u _ ih idx paths acc cnt =>
      Bool.rec (motive := fun _ => Bool)
        (List.rec (motive := fun _ => Bool) false (fun p ps _ =>
          walkC es p u acc cnt fun cur acc' cnt' => Nat.beq cur 0 &&' ih (Nat.succ idx) ps acc' cnt') paths)
        (ih (Nat.succ idx) paths acc cnt)
        (Option.rec (motive := fun _ => Bool) false (fun k => Nat.beq k idx) skip)) us

def sAddK (cP cN : Nat) (u : List Nat) (v : Nat) (added : List SignedEdge) : List Edge → Bool :=
  List.rec (motive := fun _ => List Edge → Bool) (fun _ => true)
    (fun se _ ih es =>
      Nat.beq se.target (Option.rec (motive := fun _ => Nat) 0 (fun k =>
        Option.rec (motive := fun _ => Nat) (Nat.succ se.target) (fun t => t) (getK u k)) se.skip) &&'
      lowC es se.skip (fun acc cnt => Nat.ble (Nat.add (Nat.add se.w cN) (Nat.mul 64 cnt)) acc) u 0 se.paths
        (Nat.add 65 cP) 0 &&'
      ih (appK es [⟨v, se.target, se.w⟩])) added

/-- all five axes: `F` gets the constants, the two variable lists, the edges and the component -/
def axes5 {α : Type} (ls : List LayerSpec) (ps ns : List RowSpec) (A : AdjK) (es : Vec5 (List Edge)) (w : Vec5 α)
    (F : Nat → Nat → Nat → (RowSpec → Nat) → List Edge → α → Bool) : Bool :=
  (axPl ps ns 1 (b1 1 A.h) (b1 1 A.zF) fun cP cN => F 1 cP cN (fun r => r.vars.x) es.x w.x) &&'
  (axPl ps ns 3 (b1 3 A.h) (b1 3 A.zF) fun cP cN => F 3 cP cN (fun r => r.vars.j) es.j w.j) &&'
  (axPl ps ns 4 (b1 4 A.h) (b1 4 A.zF) fun cP cN => F 4 cP cN (fun r => r.vars.k) es.k w.k) &&'
  (axOff ls ps ns (lenK ps) (lenK ns) 0 (fun L => L.d0) (Nat.add A.d0 (b1 0 A.h)) (Nat.add A.on (b1 0 A.zF))
    fun cP cN => F 0 cP cN (fun r => r.vars.a) es.a w.a) &&'
  (axOff ls ps ns (lenK ps) (lenK ns) 2 (fun L => L.d2) (Nat.add A.d2 (b1 2 A.h)) (Nat.add A.on (b1 2 A.zF))
    fun cP cN => F 2 cP cN (fun r => r.vars.i) es.i w.i)

def setC (z : Nat) (es : Vec5 (List Edge)) (f : List Edge → List Edge) (k : Vec5 (List Edge) → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k ⟨f es.a, es.x, es.i, es.j, es.k⟩) (fun z _ =>
  Nat.rec (motive := fun _ => Bool) (k ⟨es.a, f es.x, es.i, es.j, es.k⟩) (fun z _ =>
  Nat.rec (motive := fun _ => Bool) (k ⟨es.a, es.x, f es.i, es.j, es.k⟩) (fun z _ =>
  Nat.rec (motive := fun _ => Bool) (k ⟨es.a, es.x, es.i, f es.j, es.k⟩) (fun _ _ =>
    k ⟨es.a, es.x, es.i, es.j, f es.k⟩) z) z) z) z

/-! ### cancel steps -/
def validZeroK (cfg : CaseCfg) (ps ns : List RowSpec) (k : Bool) : Bool :=
  pfC cfg.layers ps 0 0 0 0 fun p0 p1 p2 kp => pfC cfg.layers ns 0 0 0 0 fun n0 n1 n2 kn =>
    eqSameK p0 p1 p2 kp n0 n1 n2 kn &&' k

def A0 : AdjK := ⟨5, 5, 0, 0, 0⟩

/-- the single axis `z` -/
def axis1 (ls : List LayerSpec) (ps ns : List RowSpec) (es : Vec5 (List Edge)) (z : Nat)
    (F : Nat → Nat → (RowSpec → Nat) → List Edge → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool)
    (axOff ls ps ns (lenK ps) (lenK ns) 0 (fun L => L.d0) 0 0 fun cP cN => F cP cN (fun r => r.vars.a) es.a) (fun z _ =>
  Nat.rec (motive := fun _ => Bool) (axPl ps ns 1 0 0 fun cP cN => F cP cN (fun r => r.vars.x) es.x) (fun z _ =>
  Nat.rec (motive := fun _ => Bool)
    (axOff ls ps ns (lenK ps) (lenK ns) 2 (fun L => L.d2) 0 0 fun cP cN => F cP cN (fun r => r.vars.i) es.i) (fun z _ =>
  Nat.rec (motive := fun _ => Bool) (axPl ps ns 3 0 0 fun cP cN => F cP cN (fun r => r.vars.j) es.j) (fun z _ =>
  Nat.rec (motive := fun _ => Bool) (axPl ps ns 4 0 0 fun cP cN => F cP cN (fun r => r.vars.k) es.k) (fun _ _ => false)
    z) z) z) z) z

def strictK (ls : List LayerSpec) (ps ns : List RowSpec) (es : Vec5 (List Edge)) (st : StrictWit) : Bool :=
  axis1 ls ps ns es st.z fun cP cN v e =>
    Bool.rec (motive := fun _ => Bool)
      (sumGeK e (maxK (lenK ps) (lenK ns)) cN cP (mapK v ns) (mapK v ps) 65 st.wit)
      (sumGeK e (maxK (lenK ps) (lenK ns)) cP cN (mapK v ps) (mapK v ns) 65 st.wit) st.isPos

def zeroCertK (ls : List LayerSpec) (ps ns : List RowSpec) (es : Vec5 (List Edge)) (zc : ZeroCert) : Bool :=
  ZeroCert.rec (motive := fun _ => Bool)
    (fun w => axes5 ls ps ns A0 es w fun _ cP cN v e w =>
      sumGeK e (maxK (lenK ps) (lenK ns)) cP cN (mapK v ps) (mapK v ns) 64 w)
    (fun w => axes5 ls ps ns A0 es w fun _ cP cN v e w =>
      sumGeK e (maxK (lenK ps) (lenK ns)) cN cP (mapK v ns) (mapK v ps) 64 w)
    (fun zN w bW => Nat.ble zN 4 &&' axes5 ls ps ns A0 es w fun z cP cN v e w =>
      Bool.rec (motive := fun _ => Bool)
        (sumGeK e (maxK (lenK ps) (lenK ns)) cP cN (mapK v ps) (mapK v ns) 64 w)
        (sumGeK e (maxK (Nat.succ (lenK ps)) (lenK ns)) cP cN (appK (mapK v ps) [1]) (mapK v ns) 64 bW)
        (Nat.beq z zN)) zc

def tailK {α : Type} (xs : List α) : List α := List.rec (motive := fun _ => List α) [] (fun _ t _ => t) xs
def dropK {α : Type} (xs : List α) : Nat → List α :=
  List.rec (motive := fun _ => Nat → List α) (fun _ => [])
    (fun x t ih n => Nat.rec (motive := fun _ => List α) t (fun k _ => x :: ih k) n) xs

/-- `checkImpose`; `n` is the padded length -/
def imposeK (n cP cN : Nat) (pos neg : List Nat) (res : List ResEdge) : List Edge → Bool :=
  List.rec (motive := fun _ => List Edge → Bool) (fun _ => true)
    (fun re _ ih es =>
      Nat.ble (Nat.succ re.i) n &&' Nat.ble (Nat.succ re.j) n &&'
      Nat.beq (Option.rec (motive := fun _ => Nat) 0 (fun v => v) (getK neg re.j)) re.u &&'
      Nat.beq (Option.rec (motive := fun _ => Nat) 0 (fun v => v) (getK pos re.i)) re.v &&'
      sumGeK es (Nat.pred n) cP cN (dropK pos re.i) (dropK neg re.j) re.w ⟨re.perm, re.paths⟩ &&'
      ih (appK es [⟨re.u, re.v, re.w⟩])) res

def resK (es : List Edge) (der : List ResEdge) : List Edge :=
  appK es (mapK (fun re => ⟨re.u, re.v, re.w⟩) der)

def cancelK (cfg : CaseCfg) (ps ns : List RowSpec) (es : Vec5 (List Edge)) (ih : Vec5 (List Edge) → Bool)
    (m : CancelMode) : Bool :=
  CancelMode.rec (motive := fun _ => Bool)
    (fun st zc => strictK cfg.layers ps ns es st &&' zeroCertK cfg.layers ps ns es zc)
    (fun zc adds => zeroCertK cfg.layers ps ns es zc &&'
      List.rec (motive := fun _ => Vec5 (List Edge) → Bool) ih
        (fun a _ ih es => Prod.rec (motive := fun _ => Bool) (fun z b => Prod.rec (motive := fun _ => Bool) (fun isNeg der =>
          (axis1 cfg.layers ps ns es z fun cP cN v e =>
            Bool.rec (motive := fun _ => Bool)
              (imposeK (maxK 1 (maxK (lenK ps) (lenK ns))) cP cN (mapK v ps) (mapK v ns) der e)
              (imposeK (maxK 1 (maxK (lenK ps) (lenK ns))) cN cP (mapK v ns) (mapK v ps) der e) isNeg) &&'
          setC z es (fun e => resK e der) ih) b) a) adds es)
    (fun st zN elim der => strictK cfg.layers ps ns es st &&' Nat.ble zN 4 &&'
      (axes5 cfg.layers ps ns A0 es elim fun z cP cN v e w =>
        Bool.rec (motive := fun _ => Bool)
          (sumGeK e (maxK (lenK ps) (lenK ns)) cP cN (mapK v ps) (mapK v ns) 64 w)
          (imposeK (maxK (Nat.succ (lenK ps)) (lenK ns)) (Nat.succ cP) cN (appK (mapK v ps) [1]) (mapK v ns) der e)
          (Nat.beq z zN)) &&'
      setC zN es (fun e => resK e der) ih)
    (fun st z1 z2 elim bW der => strictK cfg.layers ps ns es st &&' Nat.ble z1 4 &&' Nat.ble z2 4 &&'
      Bool.rec (motive := fun _ => Bool) true false (Nat.beq z1 z2) &&'
      (axes5 cfg.layers ps ns A0 es elim fun z cP cN v e w =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool)
            (sumGeK e (maxK (lenK ps) (lenK ns)) cP cN (mapK v ps) (mapK v ns) 64 w)
            (sumGeK e (maxK (Nat.succ (lenK ps)) (lenK ns)) cP cN (appK (mapK v ps) [1]) (mapK v ns) 64 bW)
            (Nat.beq z z2))
          (imposeK (maxK 1 (maxK (lenK ps) (lenK ns))) (Nat.succ cP) cN (mapK v ps) (mapK v ns) der e)
          (Nat.beq z z1)) &&'
      setC z1 es (fun e => resK e der) ih) m

def traceK (cfg : CaseCfg) (tr : List Step) : Vec5 (List Edge) → Bool :=
  List.rec (motive := fun _ => Vec5 (List Edge) → Bool) (fun _ => false)
    (fun step rest ih es =>
      Step.rec (motive := fun _ => Bool)
        (fun z start path => Nat.ble z 4 &&'
          walkC (Nat.rec (motive := fun _ => List Edge) es.a (fun z _ => Nat.rec (motive := fun _ => List Edge) es.x
            (fun z _ => Nat.rec (motive := fun _ => List Edge) es.i (fun z _ => Nat.rec (motive := fun _ => List Edge) es.j
            (fun _ _ => es.k) z) z) z) z) path start 64 0 fun cur acc cnt =>
            Nat.beq cur start &&' Nat.ble (Nat.add 65 (Nat.mul 64 cnt)) acc)
        (fun neg pos adj wits => rowsC cfg.rows [neg] fun ns => rowsC cfg.rows pos fun ps =>
          validOutK cfg ps ns adj fun A =>
          axes5 cfg.layers ps ns A es wits fun _ cP cN v e w =>
            sumGeK e (maxK (lenK ps) 1) cP cN (mapK v ps) (mapK v ns) 64 w)
        (fun neg pos adj zS vV elim added => rowsC cfg.rows [neg] fun ns => rowsC cfg.rows pos fun ps =>
          validOutK cfg ps ns adj fun A => Nat.ble zS 4 &&'
          axes5 cfg.layers ps ns A es elim (fun z cP cN v e w =>
            Bool.rec (motive := fun _ => Bool)
              (sumGeK e (maxK (lenK ps) 1) cP cN (mapK v ps) (mapK v ns) 64 w)
              (allK (fun r => Nat.beq vV (v r)) ns &&' sAddK cP cN (mapK v ps) vV added e)
              (Nat.beq z zS)) &&'
          setC zS es (fun e => edgeApp vV e added) ih)
        (fun pos neg mode => rowsC cfg.rows pos fun ps => rowsC cfg.rows neg fun ns =>
          validZeroK cfg ps ns (cancelK cfg ps ns es ih mode)) step) tr
end P20.Fast202
