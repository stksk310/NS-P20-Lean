module

public import P20.Fast.Pair
public import P20.TwoColour.MidDefs128

@[expose] public section

/-!
# Faster evaluation of the two-colour chains of `P20.Chk`

`partK` follows `partOK`, and `midsK` with `coverM` follows `groupOK`; see `P20.Fast.ChainSound`.
-/
noncomputable section

namespace P20.Fast202
local notation:35 a:36 " &&' " b:35 => Bool.rec (motive := fun _ => Bool) false b a
local notation:30 a:31 " ||' " b:30 => Bool.rec (motive := fun _ => Bool) b true a

/-! ## Two-colour chains (`P20.Chk`)

A row is one number `cell * 32 + letters`, `cell = 5 * layer + input`; `F` lists the full supports of the
twenty cells as masks.  Weights carry the offset 64, and `0` means "no edge". -/
structure KE where
  c : Nat
  a : Nat
  b : Nat
  w : Nat

/-- the sum of the layers of a node: `0` not allowed, `l + 1` layer `l`, `5` the total `F` -/
def tab2 : Nat := 3139225172407285835043395664682966733306169346575419088897
def tab3 : Nat := 236895460864761617476840103439245717921234391207040280180734801734393000551296759841149475768621432861031092557197917664342111427914281939426661497997908734071472835867713401079446529957974233625549299769233787470767259039846400

def envW (env : List KE) (c a b : Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun e _ ih =>
    ifK (Nat.beq e.b b &&' Nat.beq e.a a &&' Nat.beq e.c c) (maxK e.w ih) ih) env

/-- initial edge `a → b` on axis `c`, of bit `C` -/
def iniW (R F : List Nat) (B0 B1 B2 p0 p1 c C a b : Nat) : Nat :=
  ifK (Nat.beq a 0)
    (ifK (Nat.beq b 0) 0 (ifK (Nat.beq (Nat.mod (Nat.pred b) 5) c)
      (fN (Nat.mod (nth R (Nat.div (Nat.pred b) 5)) 32) fun m => ifK (noB m C) 0 (ifK (one m) 66 65)) 0))
    (ifK (Nat.beq (Nat.mod (Nat.pred a) 5) c)
      (fN (nth R (Nat.div (Nat.pred a) 5)) fun k => ifK (noB (Nat.mod k 32) C) 0
        (fN (nth F (Nat.div k 32)) fun f => ifK (one (low f))
          (ifK (Nat.beq c 1 &&' Nat.beq b (Nat.succ (Nat.add (Nat.mul 5 B0) 1))) (ifK (noB f 1) 65 64)
            (ifK (Nat.beq c p1 &&' (Nat.beq b (Nat.succ (Nat.add (Nat.mul 5 B1) c)) ||' Nat.beq b (Nat.succ (Nat.add (Nat.mul 5 B2) c))))
              (ifK (noB f (Nat.shiftLeft 1 p0)) 65 64) 0)) 0)) 0)

def pathK (wt : Nat → Nat → Nat) (st : Nat) (path : List Nat) : Nat → Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Bool) (fun cur s t => Nat.beq cur st &&' Nat.ble (Nat.succ t) s)
    (fun b _ ih cur s t => fN (wt cur b) fun w => ifK (Nat.beq w 0) false
      (fN (Nat.add s w) fun s => fN (Nat.add t 64) fun t => ih b s t)) path

/-- source variables of the node edges on axis `c`: rows `(index, code)` -/
def srcK (C c : Nat) (ps : List (Nat × Nat)) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun p _ ih => Prod.rec (motive := fun _ => List Nat) (fun i k =>
    ifK (noB (Nat.mod k 32) C) ih (Nat.succ (Nat.add (Nat.mul 5 i) c) :: ih)) p) ps
/-- number of positive rows with input `c` -/
def inpK (c : Nat) (ps : List (Nat × Nat)) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun p _ ih => Prod.rec (motive := fun _ => Nat) (fun _ k =>
    ifK (Nat.beq (Nat.mod (Nat.div k 32) 5) c) (Nat.succ ih) ih) p) ps
def b2n (b : Bool) : Nat := ifK b 1 0

/-- weight of the node edges on axis `c` -/
def cstK (n : Nat) (ps : List (Nat × Nat)) (adj : Option (Nat × Nat)) (c : Nat) : Nat :=
  Option.rec (motive := fun _ => Nat) (Nat.sub (Nat.add 64 (b2n (Nat.beq (Nat.mod (Nat.div n 32) 5) c))) (inpK c ps))
    (fun p => Prod.rec (motive := fun _ => Nat) (fun t u =>
      Nat.sub (Nat.add (Nat.add 64 (b2n (Nat.beq (Nat.mod (Nat.div n 32) 5) c))) (b2n (Nat.beq t c)))
        (Nat.add (inpK c ps) (b2n (Nat.beq u c)))) p) adj

def memN (a : Nat) (S : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun s _ ih => Nat.beq a s ||' ih) S

/-- continue with sources, target and weight of the node edges -/
def nodeE {β : Type} (ni n : Nat) (ps : List (Nat × Nat)) (adj : Option (Nat × Nat)) (c C : Nat)
    (k : List Nat → Nat → Nat → β) : β :=
  fL (srcK C c ps) fun S => fN (cstK n ps adj c) fun W =>
  fN (ifK (noB (Nat.mod n 32) C) 0 (Nat.succ (Nat.add (Nat.mul 5 ni) c))) fun d =>
  List.rec (motive := fun _ => β) (k [0] d (Nat.succ W)) (fun s S' _ => fN (Nat.add W (lenK (s :: S'))) fun W => k (s :: S') d W) S

def cycsK (R F : List Nat) (B0 B1 B2 p0 p1 : Nat) (env : List KE) (ni n : Nat) (ps : List (Nat × Nat))
    (adj : Option (Nat × Nat)) (cyc : List (Nat × List Nat)) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun seen => Nat.beq seen 31)
    (fun x _ ih seen => Prod.rec (motive := fun _ => Bool) (fun c path => fN (Nat.shiftLeft 1 c) fun C =>
      Nat.ble c 4 &&' (nodeE ni n ps adj c C fun S d W =>
        List.rec (motive := fun _ => Bool) false (fun st r _ =>
          pathK (fun a b => maxK (ifK (Nat.beq b d &&' memN a S) W 0) (maxK (envW env c a b) (iniW R F B0 B1 B2 p0 p1 c C a b)))
            st r st 0 0) path) &&' fN (Nat.lor C seen) ih) x) cyc

/-- value test: layers `ls` of the positive rows (as digits base 4, first digit the negative row) -/
def baseK (F : List Nat) (n : Nat) (ps : List (Nat × Nat)) (adj : Option (Nat × Nat)) : Bool :=
  fN (Nat.div n 160) fun l =>
  fN (List.rec (motive := fun _ => Nat) 0 (fun p t _ => List.rec (motive := fun _ => Nat) 0 (fun q t _ =>
      List.rec (motive := fun _ => Nat)
        (Nat.div tab2 (Nat.pow 8 (Nat.add l (Nat.add (Nat.mul 4 (Nat.div p.2 160)) (Nat.mul 16 (Nat.div q.2 160))))))
        (fun r t _ => List.rec (motive := fun _ => Nat)
          (Nat.div tab3 (Nat.pow 8 (Nat.add l (Nat.add (Nat.mul 4 (Nat.div p.2 160)) (Nat.add (Nat.mul 16 (Nat.div q.2 160)) (Nat.mul 64 (Nat.div r.2 160)))))))
          (fun _ _ _ => 0) t) t) t) ps) fun v => fN (Nat.mod v 8) fun v =>
  Option.rec (motive := fun _ => Bool) (notK (Nat.beq v 0))
    (fun p => Prod.rec (motive := fun _ => Bool) (fun t u =>
      Nat.ble t 4 &&' Nat.ble u 4 &&' Nat.ble 1 v &&' Nat.ble v 4 &&'
        noB (nth F (Nat.add (Nat.mul 5 (Nat.pred v)) t)) (Nat.shiftLeft 1 u)) p) adj

/-- the rows of a node with their codes; index out of range gives `false` -/
def getR {β : Type} (R : List Nat) (is : List Nat) (z : β) : (List (Nat × Nat) → β) → β :=
  List.rec (motive := fun _ => (List (Nat × Nat) → β) → β) (fun k => k [])
    (fun i _ ih k => Option.rec (motive := fun _ => β) z (fun n => fN n fun n => ih fun t => k ((i, n) :: t)) (getK R i)) is

def chainK (R F : List Nat) (B0 B1 B2 p0 p1 : Nat) (ch : List Chk.Step) : List KE → Bool :=
  List.rec (motive := fun _ => List KE → Bool) (fun _ => false) (fun s rest ih env =>
    Chk.Step.rec (motive := fun _ => Bool) (fun ni pos adj kid cyc =>
      getR R [ni] false fun ns => getR R pos false fun ps =>
      List.rec (motive := fun _ => Bool) false (fun n _ _ => Prod.rec (motive := fun _ => Bool) (fun _ n =>
        baseK F n ps adj &&'
        List.rec (motive := fun _ => Bool) (cycsK R F B0 B1 B2 p0 p1 env ni n ps adj cyc 0) (fun _ _ _ =>
          Nat.ble kid 4 &&' fN (Nat.shiftLeft 1 kid) fun K => cycsK R F B0 B1 B2 p0 p1 env ni n ps adj cyc K &&'
          nodeE ni n ps adj kid K fun S d W =>
            ih (List.rec (motive := fun _ => List KE) env (fun s _ ih => ⟨kid, s, d, W⟩ :: ih) S)) rest) n) ns) s) ch

/-! ### rows and supports -/
/-- letters of a word as a mask; a repeated or unknown letter gives a number above 31 -/
def wordK (bs : List Nat) (w : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun a _ ih => fN ih fun m => fN (nth bs a) fun b =>
    ifK (Nat.beq b 0 ||' notK (noB m b)) 32 (Nat.lor m b)) w
/-- place of `h` in `perm` -/
def idxK (perm : List Nat) (h : Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun p _ ih => ifK (Nat.beq p h) 0 (Nat.succ ih)) perm
/-- the letter masks of five cells, renamed -/
def cellsK (perm bs : List Nat) (sel : List (List (List Nat))) (off : Nat) : List (List Nat) :=
  mapK (fun h => mapK (wordK bs) (Option.rec (motive := fun _ => List (List Nat)) [] (fun v => v) (getK sel (Nat.add off (idxK perm h))))) [0, 1, 2, 3, 4]
def rowsK (cells : List (List Nat)) : Nat → List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => []) (fun c _ ih n => appK (mapK (fun m => Nat.add (Nat.mul n 32) m) c) (ih (Nat.succ n))) cells
def findK (cell : Nat) (R : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun n => n) (fun r _ ih n => ifK (Nat.beq (Nat.div r 32) cell) n (ih (Nat.succ n))) R
def okCells (cs : List (List Nat)) : Bool := allK (allK (fun m => Nat.ble m 31)) cs
def permOK (perm bs : List Nat) : Bool := Nat.beq (lenK perm) 5 &&' allK (fun p => Nat.ble p 4) perm &&' Nat.beq (orL bs) 31

def entryK (R1 F1 : List Nat) (sel2 : List (List (List Nat))) (perm : List Nat) (ch : List Chk.Step) : Bool :=
  fL (mapK (fun p => Nat.shiftLeft 1 p) perm) fun bs => permOK perm bs &&'
  fLL (appK (cellsK perm bs sel2 0) (cellsK perm bs sel2 5)) fun C2 => okCells C2 &&'
  fL (appK R1 (rowsK C2 10)) fun R => fL (appK F1 (mapK orL C2)) fun F =>
  fN (nth perm 0) fun p0 => fN (nth perm 1) fun p1 =>
  fN (findK 0 R 0) fun B0 => fN (findK (Nat.add 10 p0) R 0) fun B1 => chainK R F B0 B1 B1 p0 p1 ch []

def partK (sel1 sel2 : List (List (List Nat))) (data : List (List Nat × List Chk.Step)) : Bool :=
  fLL (appK (cellsK [0,1,2,3,4] [1,2,4,8,16] sel1 0) (cellsK [0,1,2,3,4] [1,2,4,8,16] sel1 5)) fun C1 => okCells C1 &&'
  fL (rowsK C1 0) fun R1 => fL (mapK orL C1) fun F1 =>
  allK (fun e => entryK R1 F1 sel2 e.1 e.2) data
end P20.Fast202

namespace P20.Fast202
local notation:35 a:36 " &&' " b:35 => Bool.rec (motive := fun _ => Bool) false b a

/-- supports of the midpoint tables, written out -/
def mSupp : List (List (List Nat)) := [[[1], [2, 3], [0, 3], [0, 4], [0, 1]],  [[1], [2, 3], [0, 3], [0, 4], [0, 2]],  [[1], [2, 3], [0, 3], [0, 4], [0, 1, 2]],  [[1], [2, 3], [0, 4], [0, 4], [0, 1]],  [[1], [2, 3], [0, 3, 4], [0, 4], [0, 1]],  [[1], [2, 3, 4], [0, 3], [0, 4], [0, 2]]]
def cellAt {α : Type} (sel : List (List α)) (n : Nat) : List α := Option.rec (motive := fun _ => List α) [] (fun v => v) (getK sel n)

/-- the cells of the keep mask, renamed (one tier) -/
def cellsD (perm bs : List Nat) (pat : List (List (List Nat))) (keep : List Bool) : List (List Nat) :=
  mapK (fun h => fN (idxK perm h) fun r => ifK (Option.rec (motive := fun _ => Bool) false (fun v => v) (getK keep r))
    (mapK (wordK bs) (cellAt pat r)) []) [0, 1, 2, 3, 4]

def mentK (R1 F1 perm bs : List Nat) (p0 p1 : Nat) (e : Chk.MEntry) : Bool :=
  Chk.MEntry.rec (motive := fun _ => Bool) (fun t keep pat ch =>
    Option.rec (motive := fun _ => Bool) false (fun v => v) (getK keep 0) &&'
    fLL (cellsD perm bs pat keep) fun C2 => okCells C2 &&'
    fL (mapK (fun h => wordK bs (cellAt (cellAt mSupp t) (idxK perm h))) [0, 1, 2, 3, 4]) fun F2 => allK (fun m => Nat.ble m 31) F2 &&'
    fL (appK R1 (rowsK (appK C2 C2) 10)) fun R => fL (appK F1 (appK F2 F2)) fun F =>
    fN (findK 0 R 0) fun B0 => fN (findK (Nat.add 10 p0) R 0) fun B1 => fN (findK (Nat.add 15 p0) R 0) fun B2 =>
    chainK R F B0 B1 B2 p0 p1 ch []) e

/-- the covering part of `groupOK`, unchanged -/
def coverM (g : List Chk.MEntry) (wit : List Nat) : Bool :=
  wit.length == 121 &&
  (Chk.mid89.zip wit).all fun y => decide (y.2 < g.length) &&
    (y.1.1 == (g.getD y.2 Chk.dME).t && Chk.agreeK y.1.2 (g.getD y.2 Chk.dME).pat (g.getD y.2 Chk.dME).keep)

def midsK (sel1 : List (List (List Nat))) (perm : List Nat) (g : List Chk.MEntry) : Bool :=
  fLL (appK (cellsK [0,1,2,3,4] [1,2,4,8,16] sel1 0) (cellsK [0,1,2,3,4] [1,2,4,8,16] sel1 5)) fun C1 => okCells C1 &&'
  fL perm fun perm => fL (mapK (fun p => Nat.shiftLeft 1 p) perm) fun bs => permOK perm bs &&'
  fL (rowsK C1 0) fun R1 => fL (mapK orL C1) fun F1 => fN (nth perm 0) fun p0 => fN (nth perm 1) fun p1 =>
  allK (mentK R1 F1 perm bs p0 p1) g
end P20.Fast202
