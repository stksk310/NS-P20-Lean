module


@[expose] public section

/-!
# E135C Shapes135: the 216 shapes by one kernel computation

A `5 × 5` Boolean table with empty diagonal and exactly two entries in every row and column is,
after renaming the vertices, one of five tables: `T`, `C`, `H`, `D` of E119R-R, or `D` read in the
other layer.  Rows are stored as 5-bit masks.  Pure computation, no imports.
-/
namespace P20.Shapes135

/-- The two targets of vertices `0..4` in the shapes `T, C, H, D` and `D` in the other layer. -/
def shapes : List (List (Nat × Nat)) := [
  [(1,2),(2,3),(3,4),(4,0),(0,1)],
  [(4,1),(0,2),(1,3),(2,4),(3,0)],
  [(1,3),(0,2),(4,3),(0,4),(2,1)],
  [(1,2),(0,2),(3,4),(0,4),(1,3)],
  [(2,4),(2,3),(3,4),(0,1),(0,1)]]

def ins (a : Nat) : List Nat → List (List Nat)
  | [] => [[a]]
  | b :: t => (a :: b :: t) :: (ins a t).map (b :: ·)

/-- The 120 renamings. -/
def perms : List (List Nat) := [1,2,3,4].foldl (fun L a => L.flatMap (ins a)) [[0]]

/-- Row `i` of the shape `s` renamed by `v`. -/
def rowOf (i : Nat) : List (Nat × Nat) → List Nat → List Nat → Nat
  | e :: s, y :: w, v => cond (Nat.beq y i) (2 ^ v.getD e.1 0 + 2 ^ v.getD e.2 0) (rowOf i s w v)
  | _, _, _ => 0

/-- Test that the five row masks are the shape `s` renamed by `v`. -/
def isImg (r0 r1 r2 r3 r4 : Nat) (s : List (Nat × Nat)) (v : List Nat) : Bool :=
  Nat.beq (rowOf 0 s v v) r0 && Nat.beq (rowOf 1 s v v) r1 && Nat.beq (rowOf 2 s v v) r2 &&
    Nat.beq (rowOf 3 s v v) r3 && Nat.beq (rowOf 4 s v v) r4

/-- Rows with two entries, none at `i`: the mask and the same row in base 8 (to add columns). -/
def rowsAt (i : Nat) : List (Nat × Nat) :=
  [(3,9),(5,65),(9,513),(17,4097),(6,72),(10,520),(18,4104),(12,576),(20,4160),(24,4608)].filter
    fun r => !(r.1.testBit i)

/-- Every table with two entries in each row and column is a renamed shape. -/
def scan : Bool :=
  (rowsAt 0).all fun r0 => (rowsAt 1).all fun r1 => (rowsAt 2).all fun r2 =>
    (rowsAt 3).all fun r3 => (rowsAt 4).all fun r4 =>
      !(Nat.beq (r0.2 + r1.2 + r2.2 + r3.2 + r4.2) 9362) ||
        shapes.any fun s => perms.any fun v => isImg r0.1 r1.1 r2.1 r3.1 r4.1 s v

theorem scan_ok : scan = true := by decide +kernel

/-- Every renaming is a bijection of `0..4`, and the renamed shape has the expected bits. -/
def permOK (v : List Nat) : Bool :=
  (List.range 5).all fun y => Nat.blt (v.getD y 0) 5 &&
    ((List.range 5).all fun z => Nat.beq y z || !(Nat.beq (v.getD y 0) (v.getD z 0))) &&
    (List.range 5).any fun z => Nat.beq (v.getD z 0) y

theorem perms_ok : perms.all permOK = true := by decide +kernel

def bitsOK (s : List (Nat × Nat)) (v : List Nat) : Bool :=
  (List.range 5).all fun y => (List.range 5).all fun b =>
    (rowOf (v.getD y 0) s v v).testBit (v.getD b 0) ==
      (Nat.beq b (s.getD y (0,0)).1 || Nat.beq b (s.getD y (0,0)).2)

theorem bits_ok : shapes.all (fun s => perms.all (bitsOK s)) = true := by decide +kernel

/-- The mask and the base 8 value of a row of Booleans. -/
def mask (f : Nat → Bool) : Nat × Nat :=
  ((f 0).toNat + 2 * (f 1).toNat + 4 * (f 2).toNat + 8 * (f 3).toNat + 16 * (f 4).toNat,
   (f 0).toNat + 8 * (f 1).toNat + 64 * (f 2).toNat + 512 * (f 3).toNat + 4096 * (f 4).toNat)

def five (f : Nat → Bool) : Nat :=
  (f 0).toNat + (f 1).toNat + (f 2).toNat + (f 3).toNat + (f 4).toNat

theorem mask_mem (f : Nat → Bool) (h : five f = 2) (i : Nat) (hi : i < 5) (d : f i = false) :
    mask f ∈ rowsAt i := by
  have key : ∀ a b c d e : Bool, a.toNat + b.toNat + c.toNat + d.toNat + e.toNat = 2 →
      ∀ i : Fin 5, [a,b,c,d,e].getD i.1 false = false →
        (a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat + 16 * e.toNat,
         a.toNat + 8 * b.toNat + 64 * c.toNat + 512 * d.toNat + 4096 * e.toNat) ∈ rowsAt i.1 := by
    decide
  refine key _ _ _ _ _ h ⟨i, hi⟩ ?_
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => exact d

theorem mask_bit (f : Nat → Bool) (j : Nat) (hj : j < 5) : (mask f).1.testBit j = f j := by
  have key : ∀ a b c d e : Bool, ∀ j : Fin 5,
      (a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat + 16 * e.toNat).testBit j.1 =
        [a,b,c,d,e].getD j.1 false := by decide
  refine (key _ _ _ _ _ ⟨j, hj⟩).trans ?_
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl

/-- `b` is one of the two targets of `y` in the shape `s`. -/
def target (s : List (Nat × Nat)) (y b : Nat) : Bool :=
  Nat.beq b (s.getD y (0,0)).1 || Nat.beq b (s.getD y (0,0)).2

theorem perm_lt {v : List Nat} (hv : v ∈ perms) {y : Nat} (hy : y < 5) : v.getD y 0 < 5 := by
  have u := List.all_eq_true.mp (List.all_eq_true.mp perms_ok v hv) y (List.mem_range.mpr hy)
  simp only [Bool.and_eq_true] at u
  exact Nat.le_of_ble_eq_true u.1.1

/-- **The 216 shapes.** A 5 × 5 table with empty diagonal and two entries in every row and
column is one of the five shapes after a renaming. -/
theorem classify (B : Nat → Nat → Bool) (diag : ∀ i, i < 5 → B i i = false)
    (row : ∀ i, i < 5 → five (B i) = 2) (col : ∀ j, j < 5 → five (fun i => B i j) = 2) :
    ∃ s, s ∈ shapes ∧ ∃ v, v ∈ perms ∧
      ∀ y b, y < 5 → b < 5 → B (v.getD y 0) (v.getD b 0) = target s y b := by
  have m := fun i hi => mask_mem (B i) (row i hi) i hi (diag i hi)
  have e : (mask (B 0)).2 + (mask (B 1)).2 + (mask (B 2)).2 + (mask (B 3)).2 + (mask (B 4)).2
      = 9362 := by
    have c0 := col 0 (by omega)
    have c1 := col 1 (by omega)
    have c2 := col 2 (by omega)
    have c3 := col 3 (by omega)
    have c4 := col 4 (by omega)
    simp only [five] at c0 c1 c2 c3 c4
    simp only [mask]
    omega
  have h := scan_ok
  unfold scan at h
  have h := List.all_eq_true.mp h _ (m 0 (by omega))
  have h := List.all_eq_true.mp h _ (m 1 (by omega))
  have h := List.all_eq_true.mp h _ (m 2 (by omega))
  have h := List.all_eq_true.mp h _ (m 3 (by omega))
  have h := List.all_eq_true.mp h _ (m 4 (by omega))
  rw [e] at h
  have h : (shapes.any fun s => perms.any fun v => isImg (mask (B 0)).1 (mask (B 1)).1
      (mask (B 2)).1 (mask (B 3)).1 (mask (B 4)).1 s v) = true := h
  obtain ⟨s, hs, h⟩ := List.any_eq_true.mp h
  obtain ⟨v, hv, h⟩ := List.any_eq_true.mp h
  refine ⟨s, hs, v, hv, ?_⟩
  simp only [isImg, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩ := h
  have r : ∀ i, i < 5 → rowOf i s v v = (mask (B i)).1 := by
    intro i hi
    match i, hi with
    | 0, _ => exact Nat.eq_of_beq_eq_true h0
    | 1, _ => exact Nat.eq_of_beq_eq_true h1
    | 2, _ => exact Nat.eq_of_beq_eq_true h2
    | 3, _ => exact Nat.eq_of_beq_eq_true h3
    | 4, _ => exact Nat.eq_of_beq_eq_true h4
  intro y b hy hb
  have u := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp bits_ok s hs) v hv) y (List.mem_range.mpr hy)) b (List.mem_range.mpr hb)
  rw [r _ (perm_lt hv hy), mask_bit _ _ (perm_lt hv hb)] at u
  exact eq_of_beq u

theorem perm_inj {v : List Nat} (hv : v ∈ perms) {y z : Nat} (hy : y < 5) (hz : z < 5)
    (e : v.getD y 0 = v.getD z 0) : y = z := by
  have u := List.all_eq_true.mp (List.all_eq_true.mp perms_ok v hv) y (List.mem_range.mpr hy)
  simp only [Bool.and_eq_true] at u
  have w := List.all_eq_true.mp u.1.2 z (List.mem_range.mpr hz)
  rw [e] at w
  rcases Bool.or_eq_true _ _ |>.mp w with w | w
  · exact Nat.eq_of_beq_eq_true w
  · simp at w

theorem perm_onto {v : List Nat} (hv : v ∈ perms) {y : Nat} (hy : y < 5) :
    ∃ z, z < 5 ∧ v.getD z 0 = y := by
  have u := List.all_eq_true.mp (List.all_eq_true.mp perms_ok v hv) y (List.mem_range.mpr hy)
  simp only [Bool.and_eq_true] at u
  obtain ⟨z, hz, e⟩ := List.any_eq_true.mp u.2
  exact ⟨z, List.mem_range.mp hz, Nat.eq_of_beq_eq_true e⟩

end P20.Shapes135
