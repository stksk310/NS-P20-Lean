module

public import P20.Fast.Trace
public import P20.Checker.Builder202

@[expose] public section

/-!
# Faster construction of the one-colour systems

`singleK` follows `checkSingleCase`; see `P20.Fast.SingleSound` for the proof.
-/
noncomputable section

namespace P20.Fast202
open P20.Chk202 P20.Builder202
local notation:35 a:36 " &&' " b:35 => Bool.rec (motive := fun _ => Bool) false b a
local notation:30 a:31 " ||' " b:30 => Bool.rec (motive := fun _ => Bool) b true a

/-- evaluate a number before using it -/
def fN {β : Type} (n : Nat) (k : Nat → β) : β := Nat.rec (motive := fun _ => β) (k 0) (fun m _ => k (Nat.succ m)) n
/-- evaluate a list of numbers before using it -/
def fL {β : Type} (xs : List Nat) : (List Nat → β) → β :=
  List.rec (motive := fun _ => (List Nat → β) → β) (fun k => k [])
    (fun x _ ih k => fN x fun x => ih fun ys => k (x :: ys)) xs
def fB {β : Type} (b : Bool) (k : Bool → β) : β := Bool.rec (motive := fun _ => β) (k false) (k true) b

/-! masks below 32 -/
def one (m : Nat) : Bool := Nat.ble (Nat.succ (Nat.mul 64 (Nat.land m (Nat.pred m)))) m
def low (m : Nat) : Nat := Nat.land m (Nat.pred m)
def subM (a b : Nat) : Nat := Nat.xor a (Nat.land a b)
def subE (a b : Nat) : Bool := Nat.beq (Nat.land a b) a
/-- bit `B` absent -/
def noB (m B : Nat) : Bool := Nat.beq (Nat.land m B) 0
def notK (b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) true false b
def ifK {α : Type} (c : Bool) (t e : α) : α := Bool.rec (motive := fun _ => α) e t c
def orL (xs : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun x _ ih => Nat.lor x ih) xs
def nth (xs : List Nat) (n : Nat) : Nat := Option.rec (motive := fun _ => Nat) 0 (fun v => v) (getK xs n)

/-! ## Support of a one-colour case -/
/-- transferred lower mask of one cell: `S` source bit, `D` destination bit, `t` = broad three-atom cell -/
def loCell (S D : Nat) (t : Bool) (ws : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun pos _ ih =>
    ifK (noB pos S) ih (Nat.lor (ifK (Nat.beq pos S) (ifK t D 5) (Nat.lor D (subM pos S))) ih)) ws
def zipK {β : Type} (f : Nat → Nat → List Nat → β) (cs : List Nat) : List Nat → List (List Nat) → List β :=
  List.rec (motive := fun _ => List Nat → List (List Nat) → List β) (fun _ _ => [])
    (fun c _ ih tab ws => List.rec (motive := fun _ => List β) [] (fun w tab' _ =>
      List.rec (motive := fun _ => List β) [] (fun x ws' _ => f c w x :: ih tab' ws') ws) tab) cs
/-- transpose test: which of the five masks contain bit `Z` -/
def col (Z : Nat) (ms : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun m _ ih B => ifK (noB m Z) (ih (Nat.mul 2 B)) (Nat.lor B (ih (Nat.mul 2 B)))) ms 1
def cutK (ms : List Nat) (hs : List Nat) : Nat → List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun h _ ih Z => subM h (col Z ms) :: ih (Nat.mul 2 Z)) hs
def hitK (n : Nat) (f : Nat → Nat) (xs : List Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun x t ih n => Nat.rec (motive := fun _ => List Nat) (f x :: t) (fun k _ => x :: ih k) n) xs n
def takeK (xs : List Nat) : Nat → List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun x _ ih n => Nat.rec (motive := fun _ => List Nat) [] (fun k _ => x :: ih k) n) xs
def skipK (n : Nat) (xs : List Nat) : List Nat := Nat.rec (motive := fun _ => List Nat → List Nat) (fun xs => xs)
  (fun _ ih xs => ih (tailK xs)) n xs

def supportK (tab : List Nat) (words : List (List Nat)) (broad : Bool) (k : List Nat → List Nat → Bool) : Bool :=
  fL (zipK (fun S w ws => loCell S (Nat.xor S 5) (broad &&' one (low (low w))) ws) [4,4,4,4,4,1,1,1,1,1] tab words) fun lt =>
  fL (zipK (fun c w _ => ifK (Nat.ble 32 c) (ifK (noB w 1) (Nat.land (Nat.land c 31) 27) (Nat.land c 31)) (ifK (noB w 4) (Nat.land c 30) c))
     [30,29,27,23,15,62,61,59,55,47] tab words) fun ht =>
  fL (hitK 2 (Nat.lor (nth tab 0)) (hitK 5 (Nat.lor (nth tab 7)) lt)) fun lt =>
  fL (hitK 2 (Nat.land (nth tab 0)) (hitK 5 (Nat.land (nth tab 7)) ht)) fun ht =>
  fL (appK (cutK (skipK 5 lt) (takeK ht 5) 1) (cutK (takeK lt 5) (skipK 5 ht) 1)) fun ht =>
  k (appK tab lt) (appK tab ht)

/-! ## Rows and edges -/
/-- per-axis row edges, in order; `f c w u` are the edges of row `(c, w)` with variable `u` -/
def edgesK (av : Nat → Nat → Nat) (f : Nat → Nat → Nat → List Edge → List Edge) (Z : Nat) (rows : List (Nat × Nat)) : Nat → List Edge :=
  List.rec (motive := fun _ => Nat → List Edge) (fun _ => [])
    (fun r _ ih n => Prod.rec (motive := fun _ => List Edge) (fun c w =>
      ifK (noB (av c w) Z) (ih n) (f c w n (ih (Nat.succ n)))) r) rows

def specK (av : Nat → Nat → Nat) (rows : List (Nat × Nat)) : Nat → Nat → Nat → Nat → Nat → List RowSpec :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → List RowSpec) (fun _ _ _ _ _ => [])
    (fun r _ ih a x i j k => Prod.rec (motive := fun _ => List RowSpec) (fun c w =>
      fN (av c w) fun m =>
      fB (noB m 1) fun ba => fB (noB m 2) fun bx => fB (noB m 4) fun bi => fB (noB m 8) fun bj => fB (noB m 16) fun bk =>
      ⟨Nat.div c 5, Nat.mod c 5, ⟨ifK ba 0 a, ifK bx 0 x, ifK bi 0 i, ifK bj 0 j, ifK bk 0 k⟩⟩ ::
        ih (ifK ba a (Nat.succ a)) (ifK bx x (Nat.succ x)) (ifK bi i (Nat.succ i)) (ifK bj j (Nat.succ j)) (ifK bk k (Nat.succ k))) r) rows

def rawK (words : List (List Nat)) : Nat → List (Nat × Nat) :=
  List.rec (motive := fun _ => Nat → List (Nat × Nat)) (fun _ => [])
    (fun ws _ ih c => appK (mapK (fun w => (c, w)) ws) (ih (Nat.succ c))) words

/-- which of the next five cells equal `Z` -/
def pureK (Z : Nat) (hs : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun h _ ih B => ifK (Nat.beq h Z) (Nat.lor B (ih (Nat.mul 2 B))) (ih (Nat.mul 2 B))) hs 1

def splitK (Z : Nat) (hi : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun h _ ih s => ifK (Nat.beq s 0) 0
      (ifK (Nat.beq (Nat.land s 1) 0) (ih (Nat.div s 2))
        (ifK (one (low h) &&' notK (noB h Z)) (Nat.lor (subM h Z) (ih (Nat.div s 2))) (ih (Nat.div s 2))))) hi

def avS (hi : List Nat) (st0 : Bool) (c w : Nat) : Nat :=
  fN (nth hi c) fun hc => ifK (Nat.ble 10 c ||' (st0 &&' one (low (low hc)))) hc w

def rowES (hi : List Nat) (st0 : Bool) (Z : Nat) (km bm : Nat) (xy : Bool) (l0 l1 l2 l3 c w u : Nat) (tl : List Edge) : List Edge :=
  fN (nth hi c) fun hc =>
  fB (one (ifK (Nat.ble 10 c ||' (st0 &&' one (low (low hc)))) hc w)) fun ao =>
  fB (one hc) fun so =>
  (fun tl => ⟨u, 0, ifK ao 66 (ifK (noB w Z) 64 65)⟩ ::
    ifK ao (ifK so (⟨u, 1, 64⟩ :: ⟨1, u, 64⟩ :: tl) (⟨u, 1, 65⟩ :: ⟨1, u, 63⟩ :: tl)) tl)
  ((fun tl =>
    fB (notK (subE km hc)) fun mk =>
    fB (notK (Nat.beq (subM (nth [l0, l1, l2, l3] (Nat.div c 5)) (Nat.shiftLeft 1 (Nat.mod c 5))) 0) ||'
        (mk &&' (ifK (Nat.ble 10 c) xy (notK so) ||' (one (low km) &&' noB km (Nat.shiftLeft 1 (Nat.mod c 5)))))) fun s1 =>
    ifK s1 (⟨1, u, 65⟩ :: tl)
      (ifK (mk ||' notK (subE bm hc) ||' (xy &&' one (low hc))) (⟨1, u, 64⟩ :: tl) tl))
  (fN (ifK (Nat.beq (Nat.div c 5) 0 ||' Nat.beq (Nat.div c 5) 3) 4 1) fun M =>
    ifK (noB (nth hi (ifK (Nat.ble c 9) (Nat.add c 10) (Nat.sub c 10))) Z)
      (ifK (Nat.beq Z M) (⟨0, u, 63⟩ :: tl)
        (ifK (notK (noB w M) ||' Nat.beq hc M) (⟨0, u, 64⟩ :: tl) tl)) tl))

def axisS (lo hi : List Nat) (sp : Nat) (st0 : Bool) (raw : List (Nat × Nat)) (z Z : Nat) : List Edge :=
  fN (pureK Z (takeK hi 5)) fun l0 => fN (pureK Z (takeK (skipK 5 hi) 5)) fun l1 =>
  fN (pureK Z (takeK (skipK 10 hi) 5)) fun l2 => fN (pureK Z (skipK 15 hi)) fun l3 =>
  fN (Nat.lor (splitK Z (takeK hi 10) sp) (Nat.lor l0 (Nat.lor l1 (Nat.lor l2 l3)))) fun km =>
  fN (Nat.lor Z (Nat.lor km (Nat.lor (ifK (Nat.beq l0 0) 0 (nth lo z)) (Nat.lor (ifK (Nat.beq l1 0) 0 (nth lo (Nat.add 5 z)))
    (Nat.lor (ifK (Nat.beq l2 0) 0 (nth lo (Nat.add 10 z))) (ifK (Nat.beq l3 0) 0 (nth lo (Nat.add 15 z)))))))) fun bm =>
  fB (notK (Nat.beq (Nat.lor l0 l1) 0)) fun xy =>
  ⟨1, 0, 65⟩ :: edgesK (avS hi st0) (rowES hi st0 Z km bm xy l0 l1 l2 l3) Z raw 2

def buildSK (tab : List Nat) (sp : Nat) (words : List (List Nat)) (stage : Nat) (isMid : Bool)
    (k : CaseCfg → Vec5 (List Edge) → Bool) : Bool :=
  fB (Nat.beq stage 0) fun st0 =>
  supportK tab words st0 fun lo hi =>
    (fun raw => k ⟨layersSingle isMid, fVecSingle isMid, hi, specK (avS hi st0) raw 2 2 2 2 2⟩
      ⟨axisS lo hi sp st0 raw 0 1, axisS lo hi sp st0 raw 1 2, axisS lo hi sp st0 raw 2 4,
       axisS lo hi sp st0 raw 3 8, axisS lo hi sp st0 raw 4 16⟩)
    (appK (rawK (ifK isMid (List.rec (motive := fun _ => List (List Nat)) [] (fun a t _ => a :: List.rec (motive := fun _ => List (List Nat)) [] (fun a t _ => a :: List.rec (motive := fun _ => List (List Nat)) [] (fun a t _ => a :: List.rec (motive := fun _ => List (List Nat)) [] (fun a t _ => a :: List.rec (motive := fun _ => List (List Nat)) [] (fun a _ _ => [a]) t) t) t) t) words) words) 0)
      (ifK (Nat.beq stage 2) [(10, 0), (11, 0), (13, 0), (14, 0), (16, 0), (17, 0), (18, 0), (19, 0)] []))

def singleK (tab : List Nat) (sp : Nat) (words : List (List Nat)) (stage : Nat) (isMid : Bool) (tr : List Step) : Bool :=
  Nat.beq (lenK tab) 10 &&' Nat.beq (lenK words) 10 &&' allK (fun m => Nat.ble m 31) tab &&'
  allK (allK (fun m => Nat.ble m 31)) words &&'
  buildSK tab sp words stage isMid fun cfg es => traceK cfg tr es
end P20.Fast202
