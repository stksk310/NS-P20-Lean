module

public import P20.Owned.Tour120
public import P20.Owned.Pos120

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
open P20.Wheel
variable (S : NS)


theorem nodup5 {a b c d e : Int} (h : a≠b ∧ a≠c ∧ a≠d ∧ a≠e ∧ b≠c ∧ b≠d ∧ b≠e ∧ c≠d ∧ c≠e ∧ d≠e) :
    [a,b,c,d,e].Nodup := by
  simp [List.nodup_cons]; omega

theorem distinct5 {a b c d e : Int} (h : [a,b,c,d,e].Nodup) :
    a≠b ∧ a≠c ∧ a≠d ∧ a≠e ∧ b≠c ∧ b≠d ∧ b≠e ∧ c≠d ∧ c≠e ∧ d≠e := by
  simp [List.nodup_cons] at h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

/-- A packed midpoint in cyclic position, with one chosen word per row. -/
structure MidW (W : Wheel.Wh) : Prop where
  asym : S.AS
  nc : S.NoCross
  hf : S.P W.f
  mid : W.f + W.f = S.F
  frame : S.Frame W.n0 W.n1 W.n2 W.n3 W.n4
  ok : W.Ok
  fill0 : ∀ x, S.Atom x → S.Fill W.f W.n0 x → x = W.n1 ∨ x = W.n2
  fill1 : ∀ x, S.Atom x → S.Fill W.f W.n1 x → x = W.n2 ∨ x = W.n3
  fill2 : ∀ x, S.Atom x → S.Fill W.f W.n2 x → x = W.n3 ∨ x = W.n4
  fill3 : ∀ x, S.Atom x → S.Fill W.f W.n3 x → x = W.n4 ∨ x = W.n0
  fill4 : ∀ x, S.Atom x → S.Fill W.f W.n4 x → x = W.n0 ∨ x = W.n1
  /-- no column carries only the midpoint label (Packed, via `rigid117`) -/
  packed : ∀ z, S.Atom z → (∃ s, S.Entry W.f s z) → ∃ q s, q ≠ W.f ∧ S.Entry q s z

theorem sumConst {w : List Int} {c : Int} (h : ∀ x ∈ w, x = c) : w.sum = w.length * c := by
  induction w with
  | nil => simp
  | cons y w ih =>
    rw [List.sum_cons, ih (fun x hx => h x (by simp [hx])), h y (by simp)]
    simp [Int.add_mul]; omega

theorem sumErase {w : List Int} (hw : ∀ a ∈ w, S.Atom a) {x : Int} (hx : x ∈ w) :
    S.mem (w.sum - x) := by
  induction w with
  | nil => simp at hx
  | cons y w ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h
    · exact S.via (S.sumMem w (fun a ha => hw a (by simp [ha]))) (by omega)
    · have := ih (fun a ha => hw a (by simp [ha])) h
      exact S.via (S.add (hw y (by simp)).1 this) (by omega)

theorem sumApp (a b : List Int) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x a ih => rw [List.cons_append, List.sum_cons, List.sum_cons, ih]; omega

theorem sumRep (n : Nat) (a : Int) : (List.replicate n a).sum = n * a := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.sum_cons, ih]; simp [Int.add_mul]; omega

/-- a critical multiple from an explicit word and the impossibility below it -/
theorem critOf {z : Int} (c : Nat) (word : ∃ w, S.Z (mult z (c+1)) w ∧ z ∉ w)
    (no : ∀ μ : Nat, 1 ≤ μ → μ ≤ c → ∀ w, S.Z (mult z μ) w → z ∉ w → False) :
    S.Critical z (c+1) := by
  refine ⟨⟨by omega, word⟩, fun n l ⟨p,w,hw,nz⟩ => no n (by omega) (by omega) w hw nz⟩

theorem entryVal {q s z : Int} {c : Nat} (hz : S.Atom z) (e : S.Entry q s z)
    (k : S.Critical z (c+1)) : q + s = c * z := by
  obtain ⟨_,_,n,cn,hv⟩ := (S.entryIff hz).mp e
  have := S.criticalUnique cn k
  rw [hv, multValue, show n = c by omega]

theorem pfOfAtoms {p : Int} (hp : ¬ S.mem p) (h : ∀ x, S.Atom x → S.mem (p + x)) : S.PF p := by
  refine ⟨hp, fun a ha pa => ?_⟩
  obtain ⟨w,hw,e⟩ := S.factor ha
  cases w with
  | nil => simp at e; omega
  | cons x w =>
    rw [List.sum_cons] at e
    have r := S.sumMem w (fun b hb => hw b (by simp [hb]))
    exact S.via (S.add (h x (hw x (by simp))) r) (by omega)

theorem entrySelf {v y : Int} (hy : S.Atom y) (e : S.Entry v y y) : False := by
  obtain ⟨hv,_,n,_,val⟩ := (S.entryIff hy).mp e
  have vpos := S.pfPositive hv.1
  rw [multValue] at val
  have yp := hy.2.1
  have n2 : 2 ≤ n := by
    apply Classical.byContradiction; intro c
    have : (n:Int) ≤ 1 := by omega
    have : (n:Int)*y ≤ 1*y := Int.mul_le_mul_of_nonneg_right this (by omega)
    omega
  apply hv.1.1
  have := S.mult_mem hy.1 (n-1)
  rw [multValue] at this
  apply S.via this
  push_cast [show 1 ≤ n by omega]
  simp only [Int.sub_mul, Int.one_mul]; omega

namespace MidW
variable {S} {W : Wheel.Wh}

theorem rot (M : S.MidW W) : S.MidW W.rot := by
  have g := M.frame
  have d := distinct5 g.nd
  obtain ⟨d1,d2,d3,d4,d5,d6,d7,d8,d9,d10⟩ := d
  have ok := M.ok
  refine ⟨M.asym, M.nc, M.hf, M.mid, ⟨g.hx,g.hi,g.hj,g.hk,g.ha,?_,?_⟩, ?_, M.fill1, M.fill2,
    M.fill3, M.fill4, M.fill0, M.packed⟩
  · intro z hz
    rcases g.gen z hz with h|h|h|h|h <;> simp only [Wh.rot] <;> omega
  · exact nodup5 ⟨d5,d6,d7,d1.symm,d8,d9,d2.symm,d10,d3.symm,d4.symm⟩
  · refine ⟨ok.r1,ok.r2,ok.r3,ok.r4,ok.r0,ok.a1,ok.a2,ok.a3,ok.a4,ok.a0,ok.b1,ok.b2,ok.b3,ok.b4,
      ok.b0,g.hx.2.1,?_⟩
    intro w w0 w1 w2 w3 w4
    have := ok.hole ⟨w.c4,w.c0,w.c1,w.c2,w.c3⟩ w4 w0 w1 w2 w3
    simp only [Wh.dot, Wh.rot] at this ⊢
    exact ⟨fun e => this.1 (by omega), fun e => this.2 (by omega)⟩

theorem mem {c x : Int} (hc : 0 ≤ c) (hx : S.mem x) : S.mem (c*x) := S.scaleMem hx hc

theorem notMemF (M : S.MidW W) : ¬ S.mem W.f := M.hf.1.1

/-- If `f + n0` (any word with the right support) is used by an atom outside `{n1,n2}`, contradiction. -/
theorem out0 (M : S.MidW W) {x : Int} (hx : S.Atom x) (u : S.Uses (W.f + W.n0) x) :
    x = W.n1 ∨ x = W.n2 := M.fill0 x hx (.inl u)

/-- **Orientation step** (E119R-M §1 (1)), with an arbitrary word in row 0. -/
theorem orient (M : S.MidW W) {a1 b2 : Int} (ha : 0 ≤ a1)
    (r : W.f + W.n0 = a1*W.n1 + b2*W.n2) (h3 : W.b3 ≤ W.a3) : b2 ≤ W.a2 ∧ 1 ≤ W.a2 := by
  have g := M.frame
  obtain ⟨d1,d2,d3,d4,d5,d6,d7,d8,d9,d10⟩ := distinct5 g.nd
  have ok := M.ok
  have e : (W.a2+1)*W.n2 = W.n1 + (W.a3-W.b3)*W.n3 + W.b4*W.n4 := by
    have := ok.r1; have := ok.r2
    simp only [Int.add_mul, Int.sub_mul, Int.one_mul]; omega
  have m3 := mem (c := W.a3-W.b3) (by omega) g.hj.1
  have m4 := mem ok.b4 g.hk.1
  have p1 := g.hx.2.1
  have p2 := g.hi.2.1
  have a2p : 1 ≤ W.a2 := by
    apply Classical.byContradiction; intro c
    have z : W.a2 = 0 := by have := ok.a2; omega
    rw [z] at e
    rcases g.hi.2.2 W.n1 ((W.a3-W.b3)*W.n3 + W.b4*W.n4) g.hx.1 (S.add m3 m4) (by omega) with h|h
    · omega
    · exact d5 (by omega)
  refine ⟨?_,a2p⟩
  apply Classical.byContradiction; intro c
  have rest := S.add (S.add (mem ha g.hx.1) (mem (c := b2-W.a2-1) (by omega) g.hi.1)) g.hx.1
  have val : W.f + W.n0 = a1*W.n1 + (b2-W.a2-1)*W.n2 + W.n1 + (W.a3-W.b3)*W.n3 + W.b4*W.n4 := by
    rw [r]
    have : b2*W.n2 = (b2-W.a2-1)*W.n2 + (W.a2+1)*W.n2 := by
      simp only [← Int.add_mul]; congr 1; omega
    omega
  rcases (by omega : 1 ≤ W.a3-W.b3 ∨ W.a3 = W.b3) with h|h
  · have u : S.Uses (W.f + W.n0) W.n3 := by
      unfold Uses
      have m3' := mem (c := W.a3-W.b3-1) (by omega) g.hj.1
      apply S.via (S.add (S.add rest m3') m4)
      have : (W.a3-W.b3)*W.n3 = (W.a3-W.b3-1)*W.n3 + W.n3 := by
        simp only [Int.sub_mul, Int.one_mul]; omega
      omega
    rcases M.out0 (by first | exact g.ha | exact g.hx | exact g.hi | exact g.hj | exact g.hk | exact M.frame.ha | exact M.frame.hx | exact M.frame.hi | exact M.frame.hj | exact M.frame.hk | exact hw.1 _ hx | assumption) u with h|h
    · exact d5 (by omega) |>.elim
    · exact d8 h.symm |>.elim
  rcases (by have := ok.b4; omega : 1 ≤ W.b4 ∨ W.b4 = 0) with h'|h'
  · have u : S.Uses (W.f + W.n0) W.n4 := by
      unfold Uses
      have m4' := mem (c := W.b4-1) (by omega) g.hk.1
      apply S.via (S.add (S.add rest m3) m4')
      have : W.b4*W.n4 = (W.b4-1)*W.n4 + W.n4 := by
        simp only [Int.sub_mul, Int.one_mul]; omega
      omega
    rcases M.out0 (by first | exact g.ha | exact g.hx | exact g.hi | exact g.hj | exact g.hk | exact M.frame.ha | exact M.frame.hx | exact M.frame.hi | exact M.frame.hj | exact M.frame.hk | exact hw.1 _ hx | assumption) u with h|h
    · exact d7 h.symm
    · exact d9 h.symm
  · rw [h, h', Int.sub_self, Int.zero_mul, Int.zero_mul] at e
    -- (a2+1) n2 = n1 : n1 is an atom
    rcases g.hx.2.2 W.n2 (W.a2*W.n2) g.hi.1 (mem ok.a2 g.hi.1) (by
      simp only [Int.add_mul, Int.one_mul] at e; omega) with k|k
    · omega
    · have : W.a2*W.n2 ≥ 1*W.n2 := Int.mul_le_mul_of_nonneg_right a2p (by omega)
      omega

/-- positivity of the five atoms -/
theorem pos (M : S.MidW W) : 0 < W.n0 ∧ 0 < W.n1 ∧ 0 < W.n2 ∧ 0 < W.n3 ∧ 0 < W.n4 :=
  ⟨M.frame.ha.2.1, M.frame.hx.2.1, M.frame.hi.2.1, M.frame.hj.2.1, M.frame.hk.2.1⟩

/-- Orientation dichotomy: all `b ≤ a` (and then all `a ≥ 1`) or all `a < b`. -/
theorem dich (M : S.MidW W) :
    (W.b0 ≤ W.a0 ∧ W.b1 ≤ W.a1 ∧ W.b2 ≤ W.a2 ∧ W.b3 ≤ W.a3 ∧ W.b4 ≤ W.a4 ∧
      1 ≤ W.a0 ∧ 1 ≤ W.a1 ∧ 1 ≤ W.a2 ∧ 1 ≤ W.a3 ∧ 1 ≤ W.a4) ∨
    (W.a0 < W.b0 ∧ W.a1 < W.b1 ∧ W.a2 < W.b2 ∧ W.a3 < W.b3 ∧ W.a4 < W.b4) := by
  have M1 := M.rot
  have M2 := M1.rot
  have M3 := M2.rot
  have M4 := M3.rot
  -- step k : b_{k+1} ≤ a_{k+1} → b_k ≤ a_k ∧ 1 ≤ a_k
  have s2 := fun h => M.orient M.ok.a1 M.ok.r0 h
  have s3 := fun h => M1.orient M1.ok.a1 M1.ok.r0 h
  have s4 := fun h => M2.orient M2.ok.a1 M2.ok.r0 h
  have s0 := fun h => M3.orient M3.ok.a1 M3.ok.r0 h
  have s1 := fun h => M4.orient M4.ok.a1 M4.ok.r0 h
  simp only [Wh.rot] at s3 s4 s0 s1
  by_cases h0 : W.b0 ≤ W.a0
  · left; omega
  · right; omega

/-- replacing the word of row 0 keeps a packed midpoint wheel -/
theorem repl0 (M : S.MidW W) {a1 b2 : Int} (ha : 0 ≤ a1) (hb : 0 ≤ b2)
    (r : W.f + W.n0 = a1*W.n1 + b2*W.n2) : S.MidW { W with a1 := a1, b2 := b2 } := by
  have ok := M.ok
  exact ⟨M.asym, M.nc, M.hf, M.mid, M.frame,
    ⟨r, ok.r1, ok.r2, ok.r3, ok.r4, ok.a0, ha, ok.a2, ok.a3, ok.a4, ok.b0, ok.b1, hb, ok.b3, ok.b4,
     ok.p0, ok.hole⟩, M.fill0, M.fill1, M.fill2, M.fill3, M.fill4, M.packed⟩

theorem usesF1 (M : S.MidW W) (u : S.Uses (W.f + W.n1) W.n1) : False :=
  M.notMemF (by unfold Uses at u; simpa using u)

/-- **Uniqueness of the row word** (E119R-M §1), row 0. -/
theorem uniq0 (M : S.MidW W) {a1 b2 : Int} (ha : 0 ≤ a1) (hb : 0 ≤ b2)
    (r : W.f + W.n0 = a1*W.n1 + b2*W.n2) : a1 = W.a1 ∧ b2 = W.b2 := by
  have g := M.frame
  obtain ⟨d1,d2,d3,d4,d5,d6,d7,d8,d9,d10⟩ := distinct5 g.nd
  have ok := M.ok
  obtain ⟨q0,q1,q2,q3,q4⟩ := M.pos
  have r0 := ok.r0
  -- a relation `A n1 = B n2` with `A,B ≥ 1` is impossible once the bigger word is known
  have kill (A B : Int) (hA : 1 ≤ A) (e : A*W.n1 = B*W.n2)
      (pos : B ≤ W.a2) : False := by
    have hB : 1 ≤ B := by
      apply Classical.byContradiction; intro c
      have : B*W.n2 ≤ 0 := by
        have := Int.mul_le_mul_of_nonneg_right (show B ≤ 0 by omega) (Int.le_of_lt q2); simpa using this
      have : 1*W.n1 ≤ A*W.n1 := Int.mul_le_mul_of_nonneg_right hA (Int.le_of_lt q1)
      omega
    -- row 1 : f + n1 = a2 n2 + b3 n3 contains B n2, replace by A n1
    apply M.usesF1
    unfold Uses
    apply S.via (S.add (S.add (mem (c := W.a2-B) (by omega) g.hi.1) (mem (c := A-1) (by omega) g.hx.1))
      (mem ok.b3 g.hj.1))
    have := ok.r1
    simp only [Int.sub_mul, Int.one_mul]; omega
  have kill' (A B : Int) (hA : 1 ≤ A) (e : A*W.n1 = B*W.n2) (neg : A < W.b1) : False := by
    -- row 4 : f + n4 = a0 n0 + b1 n1 contains A n1, replace by B n2
    have u : S.Uses (W.f + W.n4) W.n2 := by
      have hB : 1 ≤ B := by
        apply Classical.byContradiction; intro c
        have : B*W.n2 ≤ 0 := by
          have := Int.mul_le_mul_of_nonneg_right (show B ≤ 0 by omega) (Int.le_of_lt q2); simpa using this
        have : 1*W.n1 ≤ A*W.n1 := Int.mul_le_mul_of_nonneg_right hA (Int.le_of_lt q1)
        omega
      unfold Uses
      apply S.via (S.add (S.add (mem ok.a0 g.ha.1) (mem (c := W.b1-A) (by omega) g.hx.1))
        (mem (c := B-1) (by omega) g.hi.1))
      have := ok.r4
      simp only [Int.sub_mul, Int.one_mul]; omega
    rcases M.fill4 _ (by first | exact g.ha | exact g.hx | exact g.hi | exact g.hj | exact g.hk | exact M.frame.ha | exact M.frame.hx | exact M.frame.hi | exact M.frame.hj | exact M.frame.hk | exact hw.1 _ hx | assumption) (.inl u) with h|h
    · exact d2 h.symm
    · exact d5 h.symm
  rcases (by omega : a1 < W.a1 ∨ a1 = W.a1 ∨ W.a1 < a1) with c|c|c
  · exfalso
    have e : (W.a1-a1)*W.n1 = (b2-W.b2)*W.n2 := by simp only [Int.sub_mul]; omega
    rcases M.dich with P|N
    · have := (M.orient ha r P.2.2.2.1).1
      have := ok.b2
      exact kill _ _ (by omega) e (by omega)
    · exact kill' _ _ (by omega) e (by omega)
  · subst c
    refine ⟨rfl, ?_⟩
    have : b2*W.n2 = W.b2*W.n2 := by omega
    exact Int.eq_of_mul_eq_mul_right (by omega) this
  · exfalso
    have e : (a1-W.a1)*W.n1 = (W.b2-b2)*W.n2 := by simp only [Int.sub_mul]; omega
    have M' := M.repl0 ha hb r
    rcases M.dich with P|N
    · have := ok.b2
      exact kill _ _ (by omega) e (by omega)
    · rcases M'.dich with P'|N'
      · simp only at P'; omega
      · simp only at N'; have := ok.a1; exact kill' _ _ (by omega) e (by omega)

/-- No multiple `μ n2` with `1 ≤ μ ≤ b2` is representable without `n2` (row 0). -/
theorem crit0b (M : S.MidW W) {μ : Nat} (h1 : 1 ≤ μ) (h2 : (μ:Int) ≤ W.b2) {w : List Int}
    (hw : S.Z (mult W.n2 μ) w) (nz : W.n2 ∉ w) : False := by
  have g := M.frame
  have ok := M.ok
  have sw := hw.2
  rw [multValue] at sw
  have all : ∀ x ∈ w, x = W.n1 := by
    intro x hx
    have u : S.Uses (W.f + W.n0) x := by
      unfold Uses
      apply S.via (S.add (S.add (mem ok.a1 g.hx.1) (mem (c := W.b2-μ) (by omega) g.hi.1))
        (S.sumErase hw.1 hx))
      have := ok.r0
      have : W.b2*W.n2 = (W.b2-μ)*W.n2 + μ*W.n2 := by simp only [Int.sub_mul]; omega
      omega
    rcases M.out0 (by first | exact g.ha | exact g.hx | exact g.hi | exact g.hj | exact g.hk | exact M.frame.ha | exact M.frame.hx | exact M.frame.hi | exact M.frame.hj | exact M.frame.hk | exact hw.1 _ hx | assumption) u with h|h
    · exact h
    · exact absurd (h ▸ hx) nz
  have sc := sumConst all
  have := M.uniq0 (a1 := W.a1 + w.length) (b2 := W.b2 - μ) (by have := ok.a1; omega) (by omega) (by
    have := ok.r0
    simp only [Int.add_mul, Int.sub_mul]; omega)
  omega

/-- No multiple `μ n1` with `1 ≤ μ ≤ a1` is representable without `n1` (row 0). -/
theorem crit0a (M : S.MidW W) {μ : Nat} (h1 : 1 ≤ μ) (h2 : (μ:Int) ≤ W.a1) {w : List Int}
    (hw : S.Z (mult W.n1 μ) w) (nz : W.n1 ∉ w) : False := by
  have g := M.frame
  have ok := M.ok
  have sw := hw.2
  rw [multValue] at sw
  have all : ∀ x ∈ w, x = W.n2 := by
    intro x hx
    have u : S.Uses (W.f + W.n0) x := by
      unfold Uses
      apply S.via (S.add (S.add (mem (c := W.a1-μ) (by omega) g.hx.1) (mem ok.b2 g.hi.1))
        (S.sumErase hw.1 hx))
      have := ok.r0
      have : W.a1*W.n1 = (W.a1-μ)*W.n1 + μ*W.n1 := by simp only [Int.sub_mul]; omega
      omega
    rcases M.out0 (by first | exact g.ha | exact g.hx | exact g.hi | exact g.hj | exact g.hk | exact M.frame.ha | exact M.frame.hx | exact M.frame.hi | exact M.frame.hj | exact M.frame.hk | exact hw.1 _ hx | assumption) u with h|h
    · exact absurd (h ▸ hx) nz
    · exact h
  have sc := sumConst all
  have := M.uniq0 (a1 := W.a1 - μ) (b2 := W.b2 + w.length) (by omega) (by have := ok.b2; omega) (by
    have := ok.r0
    simp only [Int.add_mul, Int.sub_mul]; omega)
  omega

/-- Critical multiple of `n2` in the positive orientation: `α = a2 + 1`. -/
theorem crit2pos (M : S.MidW W) (h3 : W.b3 ≤ W.a3) :
    S.Critical W.n2 (W.a2.toNat + 1) := by
  have g := M.frame
  obtain ⟨d1,d2,d3,d4,d5,d6,d7,d8,d9,d10⟩ := distinct5 g.nd
  have ok := M.ok
  have a2p := (M.orient ok.a1 ok.r0 h3).2
  apply S.critOf
  · refine ⟨W.n1 :: (List.replicate (W.a3-W.b3).toNat W.n3 ++ List.replicate W.b4.toNat W.n4),
      ⟨?_,?_⟩,?_⟩
    · intro a ha
      simp only [List.mem_cons, List.mem_append, List.mem_replicate] at ha
      rcases ha with rfl|⟨_,rfl⟩|⟨_,rfl⟩
      · exact g.hx
      · exact g.hj
      · exact g.hk
    · rw [List.sum_cons, sumApp, sumRep, sumRep, multValue,
        Int.toNat_of_nonneg (by omega : (0:Int) ≤ W.a3-W.b3), Int.toNat_of_nonneg ok.b4]
      have := ok.r1; have := ok.r2
      push_cast
      rw [Int.toNat_of_nonneg (by omega : (0:Int) ≤ W.a2)]
      simp only [Int.add_mul, Int.sub_mul, Int.one_mul]; omega
    · simp only [List.mem_cons, List.mem_append, List.mem_replicate, not_or]
      exact ⟨d5.symm, fun h => d8 h.2, fun h => d9 h.2⟩
  · intro μ h1 h2 w hw nz
    exact M.rot.crit0a (μ := μ) h1 (by simp only [Wh.rot]; omega) hw nz

/-- **Input determination** (E119R-M §1), row 0: a non-midpoint label in a column `y`
fed by row 0 has input the other out-neighbour. -/
theorem input0 (M : S.MidW W) {v s y z : Int} (e : S.Entry v s y) (nv : v ≠ W.f)
    (hy : (y = W.n1 ∧ z = W.n2) ∨ (y = W.n2 ∧ z = W.n1)) {c : Int} (hc : 0 ≤ c)
    (r : W.f + W.n0 = (v + s) + c*z) : s = z := by
  have g := M.frame
  obtain ⟨d1,d2,d3,d4,d5,d6,d7,d8,d9,d10⟩ := distinct5 g.nd
  have hyA : S.Atom y := by
    rcases hy with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact g.hx
    · exact g.hi
  have hzA : S.Atom z := by
    rcases hy with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact g.hi
    · exact g.hx
  obtain ⟨hv,hs,n,cn,val⟩ := (S.entryIff hyA).mp e
  have vpos := S.pfPositive hv.1
  have sy : s ≠ y := by
    intro h; subst h
    rw [multValue] at val
    have yp := hyA.2.1
    have n2 : 2 ≤ n := by
      apply Classical.byContradiction; intro c
      have : (n:Int) ≤ 1 := by omega
      have : (n:Int)*s ≤ 1*s := Int.mul_le_mul_of_nonneg_right this (by omega)
      omega
    apply hv.1.1
    have := S.mult_mem hyA.1 (n-1)
    rw [multValue] at this
    apply S.via this
    push_cast [show 1 ≤ n by omega]
    simp only [Int.sub_mul, Int.one_mul]; omega
  have refl := S.reflect M.asym hv
  apply Classical.byContradiction; intro sz
  -- s is not an out-neighbour of row 0
  have notFill : ¬ S.Fill W.f W.n0 s := by
    intro u
    rcases M.fill0 s hs u with h|h <;> rcases hy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> contradiction
  rcases (by omega : c = 0 ∨ 1 ≤ c) with c0|c1
  · subst c0
    apply notFill
    refine .inr ⟨⟨y,hyA,?_⟩,?_,?_,?_⟩
    · rw [r]; simpa using e.2.2
    · intro h; subst h; apply nv; omega
    · rw [show W.f + W.n0 - s = v by simp at r; omega]; exact hv
    · rw [show W.f + W.n0 - s = v by simp at r; omega]; rw [← M.mid]; omega
  · have nu : ¬ S.Uses (W.f + W.n0) s := fun u => notFill (.inl u)
    have czm : S.mem (c*z) := mem (by omega) hzA.1
    have czp : 0 < c*z := Int.mul_pos (by omega) hzA.2.1
    apply refl.1.1
    have key : S.F - v = (W.f + s - W.n0) + c*z := by rw [← M.mid]; omega
    rw [key]
    by_cases hp : S.P (W.f + s - W.n0)
    · exact hp.1.2 _ czm czp
    · have := (S.reflection M.asym W.f s W.n0).mpr ⟨by rwa [show S.F - W.f + W.n0 = W.f + W.n0 by
        rw [← M.mid]; omega], hp⟩
      unfold Uses at this
      exact S.add this czm

def Pos (W : Wh) : Prop := W.b0 ≤ W.a0 ∧ W.b1 ≤ W.a1 ∧ W.b2 ≤ W.a2 ∧ W.b3 ≤ W.a3 ∧ W.b4 ≤ W.a4 ∧
      1 ≤ W.a0 ∧ 1 ≤ W.a1 ∧ 1 ≤ W.a2 ∧ 1 ≤ W.a3 ∧ 1 ≤ W.a4

theorem Pos.rot {W : Wh} (h : Pos W) : Pos W.rot := by
  unfold Pos at *; simp only [Wh.rot]; omega

/-- column 2 in the positive orientation: every non-midpoint entry is `a2 n2 - n3`, and `b2 < a2`. -/
theorem col2 (M : S.MidW W) (P : Pos W) {q s : Int} (e : S.Entry q s W.n2) (nq : q ≠ W.f) :
    q + s = W.a2 * W.n2 ∧ s = W.n3 ∧ W.b2 < W.a2 := by
  have g := M.frame
  obtain ⟨d1,d2,d3,d4,d5,d6,d7,d8,d9,d10⟩ := distinct5 g.nd
  have ok := M.ok
  have val := S.entryVal g.hi e (M.crit2pos P.2.2.2.1)
  rw [Int.toNat_of_nonneg (by have := P.2.2.2.2.2.2.2.1; omega)] at val
  have s3 : s = W.n3 := M.rot.input0 (y := W.n2) e nq (.inl ⟨rfl,rfl⟩) ok.b3 (by
    simp only [Wh.rot]; rw [val]; exact ok.r1)
  refine ⟨val, s3, ?_⟩
  apply Classical.byContradiction; intro c
  have eq : W.a2 = W.b2 := by have := P.2.2.1; omega
  have s1 : s = W.n1 := M.input0 (y := W.n2) e nq (.inr ⟨rfl,rfl⟩) ok.a1 (by
    rw [val, eq]; have := ok.r0; omega)
  exact d6 (s1 ▸ s3)

/-- a vanishing `b3` puts the midpoint label in column 2 -/
theorem mid2 (M : S.MidW W) (P : Pos W) (h : W.b3 = 0) : S.Entry W.f W.n1 W.n2 := by
  have g := M.frame
  have k := M.crit2pos P.2.2.2.1
  refine ⟨M.hf, g.hx, ?_⟩
  have := S.shortSingle k (m := W.a2.toNat) (by omega)
  rw [multValue, Int.toNat_of_nonneg (by have := P.2.2.2.2.2.2.2.1; omega)] at this
  rw [show W.f + W.n1 = W.a2 * W.n2 by have := M.ok.r1; rw [h] at this; simpa using this]
  exact this

theorem hM2 (M : S.MidW W) (P : Pos W) (h : W.b3 = 0) : W.b2 < W.a2 := by
  obtain ⟨q,s,nq,e⟩ := M.packed _ M.frame.hi ⟨_, M.mid2 P h⟩
  exact (M.col2 P e nq).2.2

/-- **(2) for `j = 1`**: a non-midpoint entry in column 1 forces `a0=b0 ∧ a3=b3` or `b4 = 0`. -/
theorem step1 (M : S.MidW W) (P : Pos W) {q s : Int} (e : S.Entry q s W.n1) (nq : q ≠ W.f) :
    (W.a0 = W.b0 ∧ W.a3 = W.b3) ∨ W.b4 = 0 := by
  have g := M.frame
  have ok := M.ok
  have M1 := M.rot
  have M2 := M1.rot
  have M3 := M2.rot
  have M4 := M3.rot
  have P4 := P.rot.rot.rot.rot
  have c := M4.col2 P4 (q := q) (s := s) (by simpa only [Wh.rot] using e) (by simpa only [Wh.rot] using nq)
  simp only [Wh.rot] at c
  obtain ⟨val, s2, -⟩ := c
  -- the forcing word: a word of q + n3 plus (b2+1) n2
  have qm : S.mem (q + W.n3) := (S.entryIff g.hx |>.mp e).1.1.2 _ g.hj.1 g.hj.2.1
  obtain ⟨A,X,I,J,K,ew⟩ := S.factor5 g qm
  simp only [word5, multValue] at ew
  have pp := P
  unfold Pos at pp
  apply Wh.posCore W ok pp.1 pp.2.1 pp.2.2.1 pp.2.2.2.1 pp.2.2.2.2.1 pp.2.2.2.2.2.1
    pp.2.2.2.2.2.2.1 pp.2.2.2.2.2.2.2.1 pp.2.2.2.2.2.2.2.2.1 pp.2.2.2.2.2.2.2.2.2
    (fun h => by simpa only [Wh.rot] using M3.hM2 P.rot.rot.rot (by simpa only [Wh.rot] using h))
    (fun h => by simpa only [Wh.rot] using M4.hM2 P4 (by simpa only [Wh.rot] using h))
    (fun h => M.hM2 P h)
    (fun h => by simpa only [Wh.rot] using M1.hM2 P.rot (by simpa only [Wh.rot] using h))
    (fun h => by simpa only [Wh.rot] using M2.hM2 P.rot.rot (by simpa only [Wh.rot] using h))
    ⟨A, X, I + W.b2 + 1, J, K⟩ (show (0:Int) ≤ A by omega) (show (0:Int) ≤ X by omega)
    (show (0:Int) ≤ J by omega) (show (0:Int) ≤ K by omega)
  · simp only [Wh.dot]
    have := ok.r0
    simp only [Int.add_mul, Int.one_mul]; rw [s2] at val; omega
  · simp only; omega

theorem nboth {A B : Prop} (h : ¬(A ∧ B)) (a : A) (b : B) {C : Prop} : C := (h ⟨a,b⟩).elim

def Bad (S : NS) (f z : Int) : Prop := (∃ q s, q ≠ f ∧ S.Entry q s z) ∧ ¬ ∃ s, S.Entry f s z

theorem dist2 (M : S.MidW W) (P : Pos W) : ¬ (Bad S W.f W.n1 ∧ Bad S W.f W.n3) := by
  rintro ⟨⟨⟨q,s,nq,e⟩,-⟩,⟨⟨q',s',nq',e'⟩,m3⟩⟩
  rcases M.step1 P e nq with h|h
  · have := M.rot.col2 P.rot (q := q') (s := s') (by simpa only [Wh.rot] using e')
      (by simpa only [Wh.rot] using nq')
    simp only [Wh.rot] at this; omega
  · exact m3 ⟨_, by simpa only [Wh.rot] using M.rot.mid2 P.rot (by simpa only [Wh.rot] using h)⟩

theorem dist1 (M : S.MidW W) (P : Pos W) : ¬ (Bad S W.f W.n1 ∧ Bad S W.f W.n2) := by
  rintro ⟨⟨⟨q,s,nq,e⟩,m1⟩,⟨⟨q',s',nq',e'⟩,-⟩⟩
  have M1 := M.rot
  have M2 := M1.rot
  have M3 := M2.rot
  have M4 := M3.rot
  have c1 := M4.col2 P.rot.rot.rot.rot (q := q) (s := s) (by simpa only [Wh.rot] using e)
    (by simpa only [Wh.rot] using nq)
  simp only [Wh.rot] at c1
  rcases M1.step1 P.rot (q := q') (s := s') (by simpa only [Wh.rot] using e')
      (by simpa only [Wh.rot] using nq') with h|h
  · simp only [Wh.rot] at h; omega
  · simp only [Wh.rot] at h
    have m4 := M2.mid2 P.rot.rot (by simpa only [Wh.rot] using h)
    simp only [Wh.rot] at m4
    obtain ⟨q4,s4,nq4,e4⟩ := M.packed _ M.frame.hk ⟨_, m4⟩
    rcases M3.step1 P.rot.rot.rot (q := q4) (s := s4) (by simpa only [Wh.rot] using e4)
        (by simpa only [Wh.rot] using nq4) with h'|h'
    · simp only [Wh.rot] at h'; omega
    · simp only [Wh.rot] at h'
      exact m1 ⟨_, by simpa only [Wh.rot] using M4.mid2 P.rot.rot.rot.rot (by simpa only [Wh.rot] using h')⟩

/-- **Positive orientation**: at most one column carries non-midpoint labels only. -/
theorem posFinal (M : S.MidW W) (P : Pos W) {z z' : Int} (hz : S.Atom z) (hz' : S.Atom z')
    (hb : Bad S W.f z) (hc : Bad S W.f z') : z = z' := by
  have M1 := M.rot
  have M2 := M1.rot
  have M3 := M2.rot
  have M4 := M3.rot
  have a0 := M.dist1 P
  have a1 := M1.dist1 P.rot
  have a2 := M2.dist1 P.rot.rot
  have a3 := M3.dist1 P.rot.rot.rot
  have a4 := M4.dist1 P.rot.rot.rot.rot
  have b0 := M.dist2 P
  have b1 := M1.dist2 P.rot
  have b2 := M2.dist2 P.rot.rot
  have b3 := M3.dist2 P.rot.rot.rot
  have b4 := M4.dist2 P.rot.rot.rot.rot
  simp only [Wh.rot] at a1 a2 a3 a4 b1 b2 b3 b4
  have g := M.frame
  rcases g.gen z hz with rfl|rfl|rfl|rfl|rfl <;> rcases g.gen z' hz' with rfl|rfl|rfl|rfl|rfl <;>
  first
    | rfl
    | exact nboth a0 hb hc
    | exact nboth a0 hc hb
    | exact nboth a1 hb hc
    | exact nboth a1 hc hb
    | exact nboth a2 hb hc
    | exact nboth a2 hc hb
    | exact nboth a3 hb hc
    | exact nboth a3 hc hb
    | exact nboth a4 hb hc
    | exact nboth a4 hc hb
    | exact nboth b0 hb hc
    | exact nboth b0 hc hb
    | exact nboth b1 hb hc
    | exact nboth b1 hc hb
    | exact nboth b2 hb hc
    | exact nboth b2 hc hb
    | exact nboth b3 hb hc
    | exact nboth b3 hc hb
    | exact nboth b4 hb hc
    | exact nboth b4 hc hb

def Neg (W : Wh) : Prop := W.a0 < W.b0 ∧ W.a1 < W.b1 ∧ W.a2 < W.b2 ∧ W.a3 < W.b3 ∧ W.a4 < W.b4

theorem Neg.rot {W : Wh} (h : Neg W) : Neg W.rot := by
  unfold Neg at *; simp only [Wh.rot]; omega

/-- the envelope `W = 3f - Σ a_j n_j` of E119R-M §2 -/
def env (W : Wh) : Int := 3*W.f - (W.a0*W.n0 + W.a1*W.n1 + W.a2*W.n2 + W.a3*W.n3 + W.a4*W.n4)

theorem env_rot (W : Wh) : env W.rot = env W := by simp only [env, Wh.rot]; omega

theorem envRow (M : S.MidW W) :
    env W + W.n0 = W.b1*W.n1 + (W.b2-W.a2-1)*W.n2 + (W.b4-W.a4-1)*W.n4 := by
  have ok := M.ok
  have := ok.r4; have := ok.r0; have := ok.r2
  simp only [env, Int.sub_mul, Int.one_mul]; omega

theorem envMem0 (M : S.MidW W) (N : Neg W) : S.mem (env W + W.n0) := by
  have g := M.frame
  rw [M.envRow]
  exact S.add (S.add (mem M.ok.b1 g.hx.1) (mem (by unfold Neg at N; omega) g.hi.1))
    (mem (by unfold Neg at N; omega) g.hk.1)

/-- a word `z` of the envelope with `z2 ≥ b2` represents `2f` -/
theorem envBig (M : S.MidW W) (z : V5) (z0 : 0 ≤ z.c0) (z1 : 0 ≤ z.c1) (z3 : 0 ≤ z.c3)
    (z4 : 0 ≤ z.c4) (hz : W.dot z = env W) (big : W.b2 ≤ z.c2) : False := by
  have ok := M.ok
  have h := ok.hole ⟨W.a0 + 1 + z.c0, z.c1, W.a2 + z.c2 - W.b2, W.a3 + z.c3, W.a4 + z.c4⟩
    (by dsimp only; have := ok.a0; omega) z1 (by dsimp only; have := ok.a2; omega)
    (by dsimp only; have := ok.a3; omega) (by dsimp only; have := ok.a4; omega)
  apply h.2
  have := ok.r0
  simp only [Wh.dot, env] at hz ⊢
  simp only [Int.add_mul, Int.sub_mul, Int.one_mul]; omega

theorem envNot (M : S.MidW W) (_N : Neg W) : ¬ S.mem (env W) := by
  intro m
  have g := M.frame
  have ok := M.ok
  obtain ⟨A,X,I,J,K,ew⟩ := S.factor5 g m
  simp only [word5, multValue] at ew
  have M1 := M.rot
  have M2 := M1.rot
  have M3 := M2.rot
  have M4 := M3.rot
  -- the five rotations of `envBig`
  have e2 := M.envBig ⟨A,X,I,J,K⟩ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) (by simp only [Wh.dot]; omega)
  have e3 := M1.envBig ⟨X,I,J,K,A⟩ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) (by simp only [Wh.dot, Wh.rot, env_rot]; simp only [env] at ew ⊢; omega)
  have e4 := M2.envBig ⟨I,J,K,A,X⟩ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) (by simp only [Wh.dot, Wh.rot, env_rot]; simp only [env] at ew ⊢; omega)
  have e0 := M3.envBig ⟨J,K,A,X,I⟩ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) (by simp only [Wh.dot, Wh.rot, env_rot]; simp only [env] at ew ⊢; omega)
  have e1 := M4.envBig ⟨K,A,X,I,J⟩ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) (by simp only [Wh.dot, Wh.rot, env_rot]; simp only [env] at ew ⊢; omega)
  simp only [Wh.rot] at e3 e4 e0 e1
  -- all coordinates below b : subtract from the five-row word of 5f
  unfold Neg at _N
  have q0 : (A:Int) < W.b0 := Classical.byContradiction fun c => e0 (by (try dsimp only); omega)
  have q1 : (X:Int) < W.b1 := Classical.byContradiction fun c => e1 (by (try dsimp only); omega)
  have q2 : (I:Int) < W.b2 := Classical.byContradiction fun c => e2 (by (try dsimp only); omega)
  have q3 : (J:Int) < W.b3 := Classical.byContradiction fun c => e3 (by (try dsimp only); omega)
  have q4 : (K:Int) < W.b4 := Classical.byContradiction fun c => e4 (by (try dsimp only); omega)
  have h := ok.hole ⟨W.b0 - 1 - A, W.b1 - 1 - X, W.b2 - 1 - I, W.b3 - 1 - J, W.b4 - 1 - K⟩
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega)
  apply h.2
  have := ok.r0; have := ok.r1; have := ok.r2; have := ok.r3; have := ok.r4
  simp only [Wh.dot, env] at ew ⊢
  simp only [Int.sub_mul, Int.one_mul]; omega

/-- **The envelope is a non-midpoint pseudo-Frobenius number.** -/
theorem envP (M : S.MidW W) (N : Neg W) : S.P (env W) ∧ env W ≠ W.f := by
  have g := M.frame
  have ok := M.ok
  have M1 := M.rot
  have M2 := M1.rot
  have M3 := M2.rot
  have M4 := M3.rot
  have m0 := M.envMem0 N
  have m1 := M1.envMem0 N.rot
  have m2 := M2.envMem0 N.rot.rot
  have m3 := M3.envMem0 N.rot.rot.rot
  have m4 := M4.envMem0 N.rot.rot.rot.rot
  simp only [env_rot] at m1 m2 m3 m4
  simp only [Wh.rot] at m1 m2 m3 m4
  have pf := S.pfOfAtoms (M.envNot N) (fun x hx => by
    rcases g.gen x hx with rfl|rfl|rfl|rfl|rfl
    · exact m2
    · exact m0
    · exact m1
    · exact m3
    · exact m4)
  have sa : S.mem (W.a0*W.n0 + W.a1*W.n1 + W.a2*W.n2 + W.a3*W.n3 + W.a4*W.n4) :=
    S.add (S.add (S.add (S.add (mem ok.a0 g.ha.1) (mem ok.a1 g.hx.1)) (mem ok.a2 g.hi.1))
      (mem ok.a3 g.hj.1)) (mem ok.a4 g.hk.1)
  refine ⟨⟨pf,?_⟩,?_⟩
  · intro e
    apply M.notMemF
    apply S.via sa
    have := M.mid
    simp only [env] at e; omega
  · intro e
    apply S.gap
    apply S.via sa
    have := M.mid
    simp only [env] at e; omega

/-- **Negative orientation, column 2**: every non-midpoint label is the envelope or its reflection. -/
theorem colNeg (M : S.MidW W) (N : Neg W) {v s : Int} (e : S.Entry v s W.n2) (nv : v ≠ W.f) :
    v = env W ∨ v = S.F - env W := by
  have g := M.frame
  obtain ⟨d1,d2,d3,d4,d5,d6,d7,d8,d9,d10⟩ := distinct5 g.nd
  have ok := M.ok
  have M1 := M.rot
  have M2 := M1.rot
  have M3 := M2.rot
  have M4 := M3.rot
  have r1 := M1.envRow
  have r2 := M2.envRow
  have r3 := M3.envRow
  have r4 := M4.envRow
  simp only [env_rot] at r1 r2 r3 r4
  simp only [Wh.rot] at r1 r2 r3 r4
  have NN := N
  unfold Neg at NN
  have := ok.a0; have := ok.a1; have := ok.a2; have := ok.a3; have := ok.a4
  have ⟨ep,en⟩ := M.envP N
  have hv := ((S.entryIff g.hi).mp e).1
  have rv := S.reflect M.asym hv
  rcases (by omega : 1 ≤ W.b0 - W.a0 - 1 ∨ W.b0 - W.a0 - 1 = 0) with c|c
  · -- the reflection `Q = F - W` returns only into column 2
    have u1 : S.Uses (env W + W.n1) W.n0 := by
      unfold Uses; rw [r1]
      apply S.via (S.add (S.add (mem (c := W.b2) (by omega) g.hi.1) (mem (c := W.b3-W.a3-1) (by omega) g.hj.1))
        (mem (c := W.b0-W.a0-1-1) (by omega) g.ha.1))
      simp only [Int.sub_mul, Int.one_mul]; omega
    have u3 : S.Uses (env W + W.n3) W.n0 := by
      unfold Uses; rw [r3]
      apply S.via (S.add (S.add (mem (c := W.b4) (by omega) g.hk.1) (mem (c := W.b0-W.a0-1-1) (by omega) g.ha.1))
        (mem (c := W.b2-W.a2-1) (by omega) g.hi.1))
      simp only [Int.sub_mul, Int.one_mul]; omega
    have u4 : S.Uses (env W + W.n4) W.n0 := by
      unfold Uses; rw [r4]
      apply S.via (S.add (S.add (mem (c := W.b0-1) (by omega) g.ha.1) (mem (c := W.b1-W.a1-1) (by omega) g.hx.1))
        (mem (c := W.b3-W.a3-1) (by omega) g.hj.1))
      simp only [Int.sub_mul, Int.one_mul]; omega
    have rq := S.reflect M.asym ep
    have block (x : Int) (u : S.Uses (env W + x) W.n0) : ¬ S.Uses (S.F - env W + W.n0) x :=
      ((S.reflection M.asym _ _ _).mp u).1
    have single : S.Single (S.F - env W + W.n0) W.n2 := by
      intro x hx u
      rcases g.gen x hx with rfl|rfl|rfl|rfl|rfl
      · rfl
      · exact absurd (by unfold Uses at u; simpa using u) rq.1.1
      · exact absurd u (block _ u1)
      · exact absurd u (block _ u3)
      · exact absurd u (block _ u4)
    have eq := S.sameColumn g.hi e ⟨rq, g.ha, single⟩
    rcases g.gen s ((S.entryIff g.hi).mp e).2.1 with rfl|rfl|rfl|rfl|rfl
    · exact (S.entrySelf g.hi e).elim
    · right; omega
    all_goals exfalso; apply rv.1.1
    · unfold Uses at u1; exact S.via u1 (by omega)
    · unfold Uses at u3; exact S.via u3 (by omega)
    · unfold Uses at u4; exact S.via u4 (by omega)
  · -- the critical multiple of `n2` is `b2 + 1`
    have k : S.Critical W.n2 (W.b2.toNat + 1) := by
      apply S.critOf
      · refine ⟨W.n1 :: (List.replicate (W.a3+1).toNat W.n3 ++ (List.replicate (W.b4-W.a4-1).toNat W.n4
          ++ List.replicate (W.b1-W.a1-1).toNat W.n1)), ⟨?_,?_⟩, ?_⟩
        · intro a ha
          simp only [List.mem_cons, List.mem_append, List.mem_replicate] at ha
          rcases ha with rfl|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
          · exact g.hx
          · exact g.hj
          · exact g.hk
          · exact g.hx
        · rw [List.sum_cons, sumApp, sumApp, sumRep, sumRep, sumRep, multValue,
            Int.toNat_of_nonneg (by have := ok.a3; omega : (0:Int) ≤ W.a3+1),
            Int.toNat_of_nonneg (by omega : (0:Int) ≤ W.b4-W.a4-1),
            Int.toNat_of_nonneg (by omega : (0:Int) ≤ W.b1-W.a1-1)]
          push_cast
          rw [Int.toNat_of_nonneg (by omega : (0:Int) ≤ W.b2)]
          rw [c, Int.zero_mul] at r1
          simp only [Int.add_mul, Int.sub_mul, Int.one_mul] at r1 r2 ⊢; omega
        · simp only [List.mem_cons, List.mem_append, List.mem_replicate, not_or]
          exact ⟨d5.symm, fun h => d8 h.2, fun h => d9 h.2, fun h => d5 h.2.symm⟩
      · intro μ h1 h2 w hw nz
        exact M.crit0b (μ := μ) h1 (by omega) hw nz
    have val := S.entryVal g.hi e k
    rw [Int.toNat_of_nonneg (by omega)] at val
    have s1 : s = W.n1 := M.input0 (y := W.n2) e nv (.inr ⟨rfl,rfl⟩) ok.a1 (by
      rw [val]; have := ok.r0; omega)
    subst s1
    left
    rcases (by omega : W.b3 - W.a3 - 1 = 0 ∨ 1 ≤ W.b3 - W.a3 - 1) with c3|c3
    · rw [c3, c, Int.zero_mul, Int.zero_mul] at r1; omega
    · exfalso
      rw [c, Int.zero_mul] at r1
      have p3 := g.hj.2.1
      have big : (W.b3 - W.a3 - 1) * W.n3 ≥ 1 * W.n3 := Int.mul_le_mul_of_nonneg_right c3 (by omega)
      have neq : v ≠ env W := by intro h; omega
      apply S.excludes hv.1 ep.1 neq
      apply S.via (mem (c := W.b3-W.a3-1) (by omega) g.hj.1)
      omega

theorem labelNeg (M : S.MidW W) (N : Neg W) {v s z : Int} (hz : S.Atom z) (e : S.Entry v s z)
    (nv : v ≠ W.f) : v = env W ∨ v = S.F - env W := by
  have M1 := M.rot
  have M2 := M1.rot
  have M3 := M2.rot
  have M4 := M3.rot
  rcases M.frame.gen z hz with rfl|rfl|rfl|rfl|rfl
  · exact M.colNeg N e nv
  · have := M3.colNeg N.rot.rot.rot (v := v) (s := s) (by simpa only [Wh.rot] using e)
      (by simpa only [Wh.rot] using nv)
    simpa only [env_rot] using this
  · have := M4.colNeg N.rot.rot.rot.rot (v := v) (s := s) (by simpa only [Wh.rot] using e)
      (by simpa only [Wh.rot] using nv)
    simpa only [env_rot] using this
  · have := M1.colNeg N.rot (v := v) (s := s) (by simpa only [Wh.rot] using e)
      (by simpa only [Wh.rot] using nv)
    simpa only [env_rot] using this
  · have := M2.colNeg N.rot.rot (v := v) (s := s) (by simpa only [Wh.rot] using e)
      (by simpa only [Wh.rot] using nv)
    simpa only [env_rot] using this

/-- **E119R-M.** In a packed midpoint wheel, two non-midpoint colours that own exclusive
columns coincide. -/
theorem oneColour (M : S.MidW W) {p p' z z' : Int} (np : p ≠ W.f) (np' : p' ≠ W.f)
    (x : S.exclusive113 p z) (x' : S.exclusive113 p' z') : p' = p ∨ p' = S.F - p := by
  have mid := M.mid
  obtain ⟨hz,⟨q,i,hq,e⟩,all⟩ := x
  obtain ⟨hz',⟨q',i',hq',e'⟩,all'⟩ := x'
  have nq : q ≠ W.f := by omega
  have nq' : q' ≠ W.f := by omega
  rcases M.dich with P|N
  · have bad : MidW.Bad S W.f z := ⟨⟨q,i,nq,e⟩, fun ⟨s,es⟩ => by rcases all _ _ es with h|h <;> omega⟩
    have bad' : MidW.Bad S W.f z' := ⟨⟨q',i',nq',e'⟩, fun ⟨s,es⟩ => by rcases all' _ _ es with h|h <;> omega⟩
    have zz := M.posFinal P hz hz' bad bad'
    subst zz
    rcases all' _ _ e with h|h <;> omega
  · rcases M.labelNeg N hz e nq with h|h <;> rcases M.labelNeg N hz' e' nq' with h'|h' <;> omega

end MidW
end
end P20.NS
