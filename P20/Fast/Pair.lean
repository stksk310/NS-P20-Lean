module

public import P20.Fast.Build

@[expose] public section

/-!
# Faster construction of the two-colour systems

`pairK` follows `checkPairCase`; see `P20.Fast.PairSound` for the proof.
-/
noncomputable section

namespace P20.Fast202
open P20.Chk202 P20.Builder202
local notation:35 a:36 " &&' " b:35 => Bool.rec (motive := fun _ => Bool) false b a
local notation:30 a:31 " ||' " b:30 => Bool.rec (motive := fun _ => Bool) b true a

/-- image of a mask: `bs` are the bits of the images of `0..4` -/
def imgK (bs : List Nat) (m : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun b _ ih Z => ifK (noB m Z) (ih (Nat.mul 2 Z)) (Nat.lor b (ih (Nat.mul 2 Z)))) bs 1

def fLL {β : Type} (xs : List (List Nat)) : (List (List Nat) → β) → β :=
  List.rec (motive := fun _ => (List (List Nat) → β) → β) (fun k => k [])
    (fun x _ ih k => fL x fun x => ih fun ys => k (x :: ys)) xs

def cellW (ws : List (List Nat)) (n : Nat) : List Nat := Option.rec (motive := fun _ => List Nat) [] (fun v => v) (getK ws n)

/-- renamed words of the second colour, five cells from `off` -/
def trK (perm bs : List Nat) (words : List (List Nat)) (off : Nat) : List (List Nat) :=
  mapK (fun h => mapK (imgK bs) (cellW words (Nat.add off (invPerm perm h)))) [0, 1, 2, 3, 4]

def rowEP (hi : List Nat) (Z km bm : Nat) (act : Bool) (l0 l1 l2 l3 c w u : Nat) (tl : List Edge) : List Edge :=
  fN (nth hi c) fun hc =>
    ifK (one hc) (⟨u, 0, 66⟩ :: ⟨u, 1, 64⟩ :: ⟨1, u, 64⟩ :: tl)
      ((fun tl => ifK (one w) (⟨u, 0, 66⟩ :: ⟨u, 1, 65⟩ :: ⟨1, u, 63⟩ :: tl) (⟨u, 0, 65⟩ :: tl))
        (ifK (notK (subE km hc) ||' notK (Nat.beq (nth [l0, l1, l2, l3] (Nat.div c 5)) 0)) (⟨1, u, 65⟩ :: tl)
          (ifK (notK (subE bm hc) ||' (act &&' one (low hc))) (⟨1, u, 64⟩ :: tl) tl)))

/-- two-word cells with a two-atom union containing `Z` -/
def twoK (Z : Nat) (ws : List (List Nat)) : List Nat → Nat :=
  List.rec (motive := fun _ => List Nat → Nat) (fun _ => 0)
    (fun w _ ih hs => List.rec (motive := fun _ => Nat) 0 (fun h t _ =>
      ifK (List.rec (motive := fun _ => Bool) false (fun _ t _ => List.rec (motive := fun _ => Bool) false (fun _ _ _ => true) t) w &&'
        one (low h) &&' notK (noB h Z)) (Nat.lor h (ih t)) (ih t)) hs) ws

def axisP (ws : List (List Nat)) (hi : List Nat) (raw : List (Nat × Nat)) (z Z : Nat) : List Edge :=
  fN (pureK Z (takeK hi 5)) fun l0 => fN (pureK Z (takeK (skipK 5 hi) 5)) fun l1 =>
  fN (pureK Z (takeK (skipK 10 hi) 5)) fun l2 => fN (pureK Z (skipK 15 hi)) fun l3 =>
  fN (Nat.lor l0 (Nat.lor l1 (Nat.lor l2 l3))) fun km =>
  fN (Nat.lor (twoK Z ws hi) (Nat.lor Z (Nat.lor km (Nat.lor (ifK (Nat.beq l0 0) 0 (nth hi z)) (Nat.lor (ifK (Nat.beq l1 0) 0 (nth hi (Nat.add 5 z)))
    (Nat.lor (ifK (Nat.beq l2 0) 0 (nth hi (Nat.add 10 z))) (ifK (Nat.beq l3 0) 0 (nth hi (Nat.add 15 z))))))))) fun bm =>
  fB (notK (Nat.beq km 0)) fun act =>
  ⟨1, 0, 65⟩ :: edgesK (fun _ w => w) (rowEP hi Z km bm act l0 l1 l2 l3) Z raw 2

def buildPK (wA wB : List (List Nat)) (perm : List Nat) (isMid se : Bool)
    (k : CaseCfg → Vec5 (List Edge) → Bool) : Bool :=
  fL (mapK (fun p => Nat.shiftLeft 1 p) perm) fun bs =>
  fLL (appK (trK perm bs wB 0) (trK perm bs wB 5)) fun wB =>
  fL (appK (mapK orL wA) (mapK orL wB)) fun hi =>
  (fun ws => (fun raw => k ⟨layersPair isMid se, fVecPair isMid, hi, specK (fun _ w => w) raw 2 2 2 2 2⟩
      ⟨axisP ws hi raw 0 1, axisP ws hi raw 1 2, axisP ws hi raw 2 4, axisP ws hi raw 3 8, axisP ws hi raw 4 16⟩)
    (rawK ws 0)) (appK wA wB)

def pairK (wA wB : List (List Nat)) (perm : List Nat) (isMid se : Bool) (ex : Option (Nat × Nat)) (tr : List Step) : Bool :=
  Option.rec (motive := fun _ => Bool)
    (Nat.beq (lenK wA) 10 &&' Nat.beq (lenK wB) 10 &&' Nat.beq (lenK perm) 5 &&' allK (fun m => Nat.ble m 4) perm &&'
      allK (allK (fun m => Nat.ble m 31)) wA &&' allK (allK (fun m => Nat.ble m 31)) wB &&'
      buildPK wA wB perm isMid se fun cfg es => traceK cfg tr es)
    (fun _ => checkPairCase wA wB perm isMid se ex tr) ex
end P20.Fast202
