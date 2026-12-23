module

public import P20.LastCases.Cert138
public import P20.LastCases.MidCert138
public import P20.Fast.PairSound

@[expose] public section

/-!
# Certificate groups with the faster checkers

`groupK_sound`, `midGroupK_sound` and `pairF_sound` are what the certificate modules use.
-/
noncomputable section

namespace P20.Fast202
open P20.Chk202 P20.Builder202 P20.E138

local notation:35 a:36 " &&' " b:35 => Bool.rec (motive := fun _ => Bool) false b a

/-- `singleK` on every certificate of every group -/
def groupK (isMid : Bool) (g : List Group) : Bool :=
  allK (fun e => Prod.rec (motive := fun _ => Bool) (fun tab cs => fL tab fun tab =>
    allK (fun c => Prod.rec (motive := fun _ => Bool) (fun sp r => Prod.rec (motive := fun _ => Bool) (fun ws r =>
      Prod.rec (motive := fun _ => Bool) (fun st tr => singleK tab sp ws st isMid tr) r) r) c) cs) e) g

theorem groupK_sound {isMid : Bool} {g : List Group} (h : groupK isMid g = true) : groupOK isMid g = true := by
  unfold groupK at h
  rw [allK_eq, List.all_eq_true] at h
  unfold groupOK
  rw [List.all_eq_true]
  intro e he
  have h1 := h e he
  dsimp only at h1
  rw [fL_eq, allK_eq, List.all_eq_true] at h1
  rw [List.all_eq_true]
  exact fun c hc => singleK_sound (h1 c hc)

/-- the same for the five-cell groups of the mid colour -/
def midGroupK (g : List Group) : Bool :=
  allK (fun e => Prod.rec (motive := fun _ => Bool) (fun tab cs => fL (appK tab tab) fun tab =>
    allK (fun c => Prod.rec (motive := fun _ => Bool) (fun sp r => Prod.rec (motive := fun _ => Bool) (fun ws r =>
      Prod.rec (motive := fun _ => Bool) (fun st tr =>
        notK (Nat.beq st 0) &&' fN (Nat.add sp (Nat.mul 32 sp)) fun sp => fLL (appK ws ws) fun ws => singleK tab sp ws st true tr) r) r) c) cs) e) g

theorem midGroupK_sound {g : List Group} (h : midGroupK g = true) : midGroupOK g = true := by
  unfold midGroupK at h
  rw [allK_eq, List.all_eq_true] at h
  unfold midGroupOK
  rw [List.all_eq_true]
  intro e he
  have h1 := h e he
  dsimp only at h1
  rw [fL_eq, allK_eq, List.all_eq_true] at h1
  rw [List.all_eq_true]
  intro c hc
  have h2 := h1 c hc
  rw [fN_eq, fLL_eq, rand, Bool.and_eq_true, notK_eq, appK_eq, appK_eq] at h2
  rw [Bool.and_eq_true]
  exact ⟨singleK_sound h2.2, h2.1⟩

/-- `pairK` on evaluated arguments -/
def pairF (wA wB : List (List Nat)) (perm : List Nat) (isMid se : Bool) (ex : Option (Nat × Nat)) (tr : List Step) : Bool :=
  fLL wA fun wA => fLL wB fun wB => fL perm fun perm => fB se fun se => pairK wA wB perm isMid se ex tr

theorem pairF_sound {wA wB : List (List Nat)} {perm : List Nat} {isMid se : Bool} {ex : Option (Nat × Nat)} {tr : List Step}
    (h : pairF wA wB perm isMid se ex tr = true) : checkPairCase wA wB perm isMid se ex tr = true := by
  unfold pairF at h
  rw [fLL_eq, fLL_eq, fL_eq, fB_eq] at h
  exact pairK_sound h
end P20.Fast202
