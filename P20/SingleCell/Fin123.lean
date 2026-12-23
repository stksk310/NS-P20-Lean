module

public import P20.SingleCell.Opt123

@[expose] public section

/-! Finite choice of a word family from the letter sets of real words. -/
namespace P20.Chk

def idx5 : List Nat := [0, 1, 2, 3, 4]
def subRow (r R : Row) : Bool := idx5.all fun c => !bget r c || bget R c
def cands (R : Row) (c : Nat) : List Row :=
  if bget R c then allVecs.filter (fun r => subRow r R && bget r c) else [R]

def famOK (R : Row) (rs : List Row) (f : List (List Nat)) : Bool :=
  f.all (fun w => idx5.any (fun c => bget R c && supp (rs.getD c []) == w)) &&
  (!isDP f || idx5.all (fun c => !bget R c || rs.getD c [] != R))

def needFull (R : Row) (rs : List Row) : Bool :=
  cntT R == 2 && bget R 1 && idx5.all (fun c => !bget R c || rs.getD c [] != R)

def finOK (R : Row) : Bool :=
  (cands R 0).all fun r0 => (cands R 1).all fun r1 => (cands R 2).all fun r2 =>
  (cands R 3).all fun r3 => (cands R 4).all fun r4 =>
  needFull R [r0, r1, r2, r3, r4] || (options (supp R)).any (famOK R [r0, r1, r2, r3, r4])

theorem finAll : allVecs.all (fun R => !(decide (1 ≤ cntT R) && decide (cntT R ≤ 3)) || finOK R) = true := by
  decide +kernel



theorem finChoice (R : Row) (hR : R ∈ allVecs) (h1 : 1 ≤ cntT R) (h3 : cntT R ≤ 3)
    (r0 r1 r2 r3 r4 : Row) (c0 : r0 ∈ cands R 0) (c1 : r1 ∈ cands R 1) (c2 : r2 ∈ cands R 2)
    (c3 : r3 ∈ cands R 3) (c4 : r4 ∈ cands R 4) (hn : needFull R [r0, r1, r2, r3, r4] = false) :
    ∃ f ∈ options (supp R), famOK R [r0, r1, r2, r3, r4] f = true := by
  have h := finAll
  rw [List.all_eq_true] at h
  have h' := h R hR
  simp only [h1, h3, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at h'
  unfold finOK at h'
  simp only [List.all_eq_true] at h'
  have := h' r0 c0 r1 c1 r2 c2 r3 c3 r4 c4
  rw [hn, Bool.false_or, List.any_eq_true] at this
  exact this

theorem supp_inj : ∀ r ∈ allVecs, ∀ R ∈ allVecs, supp r = supp R → r = R := by
  have h : allVecs.all (fun r => allVecs.all (fun R => supp r != supp R || r == R)) = true := by
    decide +kernel
  intro r hr R hR e
  rw [List.all_eq_true] at h
  have := h r hr; rw [List.all_eq_true] at this
  have := this R hR
  simp only [e, bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
  exact this

end P20.Chk
