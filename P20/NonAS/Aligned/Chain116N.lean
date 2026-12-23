module

public import P20.NonAS.Aligned.Gcd116N

@[expose] public section

/-!
# E116N: the chain property of the three residual atoms (closes `ChainHyp116N`)

Put `e = k − c`. For a residual atom `a` (position `x`, depth `H` in the walk), `a + e = v_{x−1}`
lies in `Ap(S,k)` (`a + e − k = a − c ∉ S`), so `h(x−1) = H − 1`. A factorisation of `a + e`
never uses `k` nor `a` itself (`e ∉ S`). Say `a` *uses* `b` if `a + e − b ∈ S`. Summing around a
cycle of length `m ≤ 3` would put `m·e` in `S`, which the chain condition forbids (`L ≥ 2`), so the
relation is acyclic and the atoms have a topological order `b₁, b₂, b₃` (each uses only earlier ones).
Along this order any factorisation of `b_i + e` is a bag of earlier items and `c`, of weight
`x−1 + j·k` and value `H−1 + j·c`; E125W `itemsSucc` (Theorem B for `i−1 ≤ 2` items) forces `j = 0`,
extending the chain property one item at a time. (Paper: E122F checkpoint 11.)
-/

namespace P20.NS
open P20.Walk
variable {S : NS}

/-- Euclid step: `W·c − V·k = t·c − h·k` with `t < k` and `gcd(k,c)=1` gives
`W = t + j·k`, `V = h + j·c`. -/
theorem euclidPair {c k : Int} (cp : 0 < c) (kp : 0 < k) (cop : Nat.gcd k.toNat c.toNat = 1)
    {W V t h : Nat} (tk : t < k.toNat) (e : (W:Int)*c - (V:Int)*k = (t:Int)*c - (h:Int)*k) :
    ∃ j : Nat, W = t + j*k.toNat ∧ V = h + j*c.toNat := by
  have kt : (k.toNat : Int) = k := Int.toNat_of_nonneg (by omega)
  have ct : (c.toNat : Int) = c := Int.toNat_of_nonneg (by omega)
  have key : ((W : Int) - t)*c = ((V : Int) - h)*k := by
    rw [Int.sub_mul, Int.sub_mul]; omega
  by_cases ge : t ≤ W
  · have hV : h ≤ V := by
      apply Classical.byContradiction; intro hl
      have h1 : 0 ≤ ((W : Int) - t)*c := Int.mul_nonneg (by omega) (by omega)
      have h2 : ((V : Int) - h)*k < 0 := Int.mul_neg_of_neg_of_pos (by omega) kp
      omega
    have keyN : (W - t) * c.toNat = (V - h) * k.toNat := by
      have : (((W - t) * c.toNat : Nat) : Int) = (((V - h) * k.toNat : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_mul, show ((W - t : Nat) : Int) = W - t by omega,
          show ((V - h : Nat) : Int) = V - h by omega, kt, ct]; exact key
      exact_mod_cast this
    have d : k.toNat ∣ c.toNat * (W - t) := ⟨V - h, by rw [Nat.mul_comm, keyN, Nat.mul_comm]⟩
    obtain ⟨j, hj⟩ := euclidNat cop d
    refine ⟨j, by rw [Nat.mul_comm] at hj; omega, ?_⟩
    have e2 : (V - h) * k.toNat = (j * c.toNat) * k.toNat := by
      rw [← keyN, hj]; rw [Nat.mul_comm k.toNat j, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm k.toNat]
    have := Nat.eq_of_mul_eq_mul_right (by omega) e2
    omega
  · exfalso
    have hV : V ≤ h := by
      apply Classical.byContradiction; intro hl
      have h1 : ((W : Int) - t)*c < 0 := Int.mul_neg_of_neg_of_pos (by omega) cp
      have h2 : 0 ≤ ((V : Int) - h)*k := Int.mul_nonneg (by omega) (by omega)
      omega
    have keyN : (t - W) * c.toNat = (h - V) * k.toNat := by
      have : (((t - W) * c.toNat : Nat) : Int) = (((h - V) * k.toNat : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_mul, show ((t - W : Nat) : Int) = t - W by omega,
          show ((h - V : Nat) : Int) = h - V by omega, kt, ct]
        rw [Int.sub_mul, Int.sub_mul] at key ⊢; omega
      exact_mod_cast this
    have d : k.toNat ∣ c.toNat * (t - W) := ⟨h - V, by rw [Nat.mul_comm, keyN, Nat.mul_comm]⟩
    have := Nat.le_of_dvd (by omega) (euclidNat cop d)
    omega

/-- An acyclic relation on three distinct points has a topological order. -/
theorem order3 (R : Int → Int → Prop) {a1 a2 a3 : Int}
    (two : ∀ a b, R a b → R b a → False) (three : ∀ a b c, R a b → R b c → R c a → False) :
    ∃ b1 b2 b3 : Int,
      ((b1 = a1 ∧ b2 = a2 ∧ b3 = a3) ∨ (b1 = a1 ∧ b2 = a3 ∧ b3 = a2) ∨
       (b1 = a2 ∧ b2 = a1 ∧ b3 = a3) ∨ (b1 = a2 ∧ b2 = a3 ∧ b3 = a1) ∨
       (b1 = a3 ∧ b2 = a1 ∧ b3 = a2) ∨ (b1 = a3 ∧ b2 = a2 ∧ b3 = a1)) ∧
      ¬ R b1 b2 ∧ ¬ R b1 b3 ∧ ¬ R b2 b3 := by
  by_cases r12 : R a1 a2 <;> by_cases r13 : R a1 a3 <;> by_cases r21 : R a2 a1 <;>
  by_cases r23 : R a2 a3 <;> by_cases r31 : R a3 a1 <;> by_cases r32 : R a3 a2 <;>
  first
  | exact ⟨a1, a2, a3, by simp, ‹_›, ‹_›, ‹_›⟩
  | exact ⟨a1, a3, a2, by simp, ‹_›, ‹_›, ‹_›⟩
  | exact ⟨a2, a1, a3, by simp, ‹_›, ‹_›, ‹_›⟩
  | exact ⟨a2, a3, a1, by simp, ‹_›, ‹_›, ‹_›⟩
  | exact ⟨a3, a1, a2, by simp, ‹_›, ‹_›, ‹_›⟩
  | exact ⟨a3, a2, a1, by simp, ‹_›, ‹_›, ‹_›⟩
  | exact (two _ _ r12 r21).elim
  | exact (two _ _ r13 r31).elim
  | exact (two _ _ r23 r32).elim
  | exact (three _ _ _ r12 r23 r31).elim
  | exact (three _ _ _ r13 r32 r21).elim

section chain
variable {c k g η θ n m : Int}

/-- One chain step: item `n+1` (a residual atom whose `+e` factorisations use only items `≤ n`
and `c`) extends the chain property. -/
theorem chainStep {L : Nat} {X H : Nat → Nat} {nn : Nat}
    (hc : S.Atom c) (hk : S.Atom k) (lt : c < k) (cop : Nat.gcd k.toNat c.toNat = 1)
    (W : Walk k.toNat c.toNat L (hW S c k)) (last : hW S c k (k.toNat-2) + 1 = hW S c k (k.toNat-1))
    (l2 : 2 ≤ L) (hn : nn ≤ 2)
    (I : Items X H nn) (Hle : ∀ i, 1 ≤ i → i ≤ nn → H i ≤ hW S c k (X i))
    (ha : S.Atom ((X (nn+1) : Int)*c - (H (nn+1) : Int)*k))
    (ac : (X (nn+1) : Int)*c - (H (nn+1) : Int)*k ≠ c)
    (xk : X (nn+1) < k.toNat) (hd : H (nn+1) = hW S c k (X (nn+1)))
    (me : S.mem ((X (nn+1) : Int)*c - (H (nn+1) : Int)*k + (k - c)))
    (uses : ∀ b, S.Atom b → b ≠ c → b ≠ k →
      S.mem ((X (nn+1) : Int)*c - (H (nn+1) : Int)*k + (k - c) - b) →
      ∃ i, 1 ≤ i ∧ i ≤ nn ∧ b = (X i : Int)*c - (H i : Int)*k)
    (x0 : X 0 = 1) (h0 : H 0 = 0) :
    Items X H (nn+1) := by
  have cp := hc.2.1; have kp := hk.2.1
  have kt : (k.toNat : Int) = k := Int.toNat_of_nonneg (by omega)
  have ct : (c.toNat : Int) = c := Int.toNat_of_nonneg (by omega)
  generalize ea : (X (nn+1) : Int)*c - (H (nn+1) : Int)*k = a at ha ac me uses
  have a0 := ha.2.1
  -- a − c ∉ S
  have acNot : ¬ S.mem (a - c) := by
    intro h
    rcases ha.2.2 (a - c) c h hc.1 (by omega) with h0 | h0 <;> omega
  -- X ≥ 1 and H ≥ 1
  have X1 : 1 ≤ X (nn+1) := by
    apply Classical.byContradiction; intro h
    have : X (nn+1) = 0 := by omega
    rw [this] at ea
    have : (0 : Int) ≤ (H (nn+1) : Int)*k := Int.mul_nonneg (by omega) (by omega)
    simp at ea; omega
  have H1 : 1 ≤ H (nn+1) := by
    apply Classical.byContradiction; intro h
    have h0' : H (nn+1) = 0 := by omega
    rw [h0'] at ea; simp at ea
    -- a = X c with X ≥ 1; then a − c = (X−1) c ∈ S
    apply acNot
    rw [← ea, show (X (nn+1) : Int)*c - c = ((X (nn+1) - 1 : Nat) : Int)*c by
      rw [show ((X (nn+1) - 1 : Nat) : Int) = (X (nn+1) : Int) - 1 by omega, Int.sub_mul, Int.one_mul]]
    exact S.natMul hc.1 _
  -- a + e = v_{x−1} is in Ap(S,k)
  have ap : S.Ap k (((X (nn+1) - 1 : Nat) : Int)*c - ((H (nn+1) - 1 : Nat) : Int)*k) := by
    have e1 : ((X (nn+1) - 1 : Nat) : Int)*c - ((H (nn+1) - 1 : Nat) : Int)*k = a + (k - c) := by
      rw [show ((X (nn+1) - 1 : Nat) : Int) = (X (nn+1) : Int) - 1 by omega,
        show ((H (nn+1) - 1 : Nat) : Int) = (H (nn+1) : Int) - 1 by omega, Int.sub_mul, Int.sub_mul,
        Int.one_mul, Int.one_mul, ← ea]; omega
    rw [e1]
    refine ⟨me, fun h => acNot ?_⟩
    rwa [show a + (k - c) - k = a - c by omega] at h
  have down : hW S c k (X (nn+1) - 1) + 1 = H (nn+1) := by
    have := hWeq hc hk ap; omega
  -- factor a + e into atoms: each is c or an earlier item
  obtain ⟨w, hw, sw⟩ := S.factor me
  have bag : ∀ (w' : List Int), (∀ b ∈ w', S.Atom b ∧ (b = c ∨ ∃ i, 1 ≤ i ∧ i ≤ nn ∧ b = (X i : Int)*c - (H i : Int)*k)) →
      ∃ B : List Nat, Typed nn B ∧ (wt X B : Int)*c - (val H B : Int)*k = w'.sum := by
    intro w'
    induction w' with
    | nil => intro _; exact ⟨[], typed_nil nn, by simp⟩
    | cons b w' ih =>
      intro hw'
      obtain ⟨B, tB, eB⟩ := ih fun x hx => hw' x (by simp [hx])
      obtain ⟨_, hb⟩ := hw' b (by simp)
      rcases hb with hb | ⟨i, i1, i3, ei⟩
      · refine ⟨0 :: B, ?_, ?_⟩
        · intro j hj; simp at hj; rcases hj with hj | hj; omega; exact tB j hj
        · simp only [wt_cons, val_cons, List.sum_cons]; push_cast
          rw [x0, h0, Int.add_mul, Int.add_mul, ← eB, hb]; omega
      · refine ⟨i :: B, ?_, ?_⟩
        · intro j hj; simp at hj; rcases hj with hj | hj; omega; exact tB j hj
        · simp only [wt_cons, val_cons, List.sum_cons]; push_cast
          rw [Int.add_mul, Int.add_mul, ← eB, ei]; omega
  have cls : ∀ b ∈ w, S.Atom b ∧ (b = c ∨ ∃ i, 1 ≤ i ∧ i ≤ nn ∧ b = (X i : Int)*c - (H i : Int)*k) := by
    intro b hb
    have ab := hw b hb
    have sub := subOfMem w hw hb
    rw [sw] at sub
    refine ⟨ab, ?_⟩
    by_cases bc : b = c
    · exact Or.inl bc
    · have bk : b ≠ k := by
        intro ebk; rw [ebk] at sub
        exact acNot (by rwa [show a + (k - c) - k = a - c by omega] at sub)
      exact Or.inr (uses b ab bc bk sub)
  obtain ⟨B, tB, eB⟩ := bag w cls
  rw [sw] at eB
  have eB' : (wt X B : Int)*c - (val H B : Int)*k =
      ((X (nn+1) - 1 : Nat) : Int)*c - ((H (nn+1) - 1 : Nat) : Int)*k := by
    rw [eB, show ((X (nn+1) - 1 : Nat) : Int) = (X (nn+1) : Int) - 1 by omega,
      show ((H (nn+1) - 1 : Nat) : Int) = (H (nn+1) : Int) - 1 by omega, Int.sub_mul, Int.sub_mul,
      Int.one_mul, Int.one_mul, ← ea]; omega
  obtain ⟨j, wj, vj⟩ := euclidPair cp kp cop (by omega) eB'
  exact itemsSucc W last I Hle (by rw [Nat.max_def]; split <;> omega) X1 (by omega) H1 down tB wj
    (by rw [vj, Nat.mul_comm])

/-- residual atoms have a walk position `< k` and depth. -/
theorem posAtomF (t : S.AlignedNG c k g η θ n m) (h : η = S.F)
    (cop : Nat.gcd k.toNat c.toNat = 1) :
    ∀ a, S.Atom a → a ≠ c → a ≠ k →
      ∃ p d : Nat, a = (p:Int)*c - (d:Int)*k ∧ d = hW S c k p ∧ p < k.toNat := by
  have hc := t.left; have hk := t.right; have lt := t.lt; have cp := hc.2.1
  have cop' : Nat.gcd c.natAbs (c-k).natAbs = 1 := by rw [copEquiv cp lt]; exact cop
  obtain ⟨L, D, _⟩ := fSet t h cop'
  have nb := D.nBound
  intro a ha ac ak
  have pa := D.atomPure ha ak ac
  obtain ⟨d, hd, ed⟩ := D.depOf pa
  obtain ⟨_, z, ez⟩ := D.ptSpec hd
  rw [← ed] at ez
  have s0 := D.posNonneg pa (t := (d:Int)) (z := z) (by omega) ez D.mpos
  obtain ⟨lk, hh⟩ := walkPos hc hk ⟨pa.1.1, pa.2⟩ (by omega) (by omega) s0 ez
  refine ⟨((d:Int) + z).toNat, d, ?_, by omega, by omega⟩
  rw [Int.toNat_of_nonneg s0, ez, Int.mul_sub, Int.add_mul]; rw [Int.mul_comm (d:Int) c]; omega

end chain

/-- **The chain property holds**: `ChainHyp116N` without assumptions. -/
theorem chainHyp116N : ChainHyp116N := by
  intro T five _ _ c k g η θ n m t h _
  have hc := t.left; have hk := t.right; have lt := t.lt; have cp := hc.2.1; have kp := hk.2.1
  have cop := gcdOne five t h
  obtain ⟨L, l2, _, W, last⟩ := walkOf t h cop
  obtain ⟨L', l2', eL', chain⟩ := fChain t h
  obtain ⟨_, hm, hθ⟩ := fOrder t h
  have second := t.second
  rw [hm, hθ] at second
  have eF : T.F = g + k - c := by omega
  -- m·e ∉ S for m = 1, 2, 3
  have eNot : ¬ T.mem (k - c) := by
    intro me
    rcases hk.2.2 c (k - c) hc.1 me (by omega) with h0 | h0 <;> omega
  have e2 : ¬ T.mem (2*(k-c)) := by
    intro me
    have m1 : T.mem ((1:Nat)*k) := by simpa using hk.1
    have := (chain _ m1).mpr ⟨1, by omega, rfl⟩
    apply this
    have := T.add me hc.1
    rwa [show 2*(k-c) + c = (1:Nat)*k + k - c by push_cast; omega] at this
  have e3 : ¬ T.mem (3*(k-c)) := by
    intro me
    by_cases L3 : 3 ≤ L'
    · have m2 : T.mem ((2:Nat)*k) := by
        have := T.add hk.1 hk.1; rwa [show k + k = ((2:Nat):Int)*k by push_cast; omega] at this
      have := (chain _ m2).mpr ⟨2, by omega, rfl⟩
      apply this
      have := T.add me (T.add hc.1 hc.1)
      rwa [show 3*(k-c) + (c+c) = (2:Nat)*k + k - c by push_cast; omega] at this
    · have L2 : L' = 2 := by omega
      subst L2
      apply T.gap
      have := T.add me hc.1
      rw [eF]; rwa [show 3*(k-c) + c = g + k - c by push_cast at eL'; omega] at this
  -- the "uses" relation
  let R : Int → Int → Prop := fun a b => T.mem (a + (k - c) - b)
  have self : ∀ a, ¬ R a a := by
    intro a ra; exact eNot (by simp only [R] at ra; rwa [show a + (k - c) - a = k - c by omega] at ra)
  have two : ∀ a b, R a b → R b a → False := by
    intro a b r1 r2
    exact e2 (by have := T.add r1 r2; rwa [show a + (k-c) - b + (b + (k-c) - a) = 2*(k-c) by omega] at this)
  have three : ∀ a b d, R a b → R b d → R d a → False := by
    intro a b d r1 r2 r3
    exact e3 (by
      have := T.add (T.add r1 r2) r3
      rwa [show a + (k-c) - b + (b + (k-c) - d) + (d + (k-c) - a) = 3*(k-c) by omega] at this)
  -- every residual atom a has a + e ∈ S
  have plusE : ∀ a, T.Atom a → a ≠ c → a ≠ k → T.mem (a + (k - c)) := by
    intro a ha ac ak
    apply Classical.byContradiction; intro hn
    obtain ⟨j, _, ej⟩ := (chain a ha.1).mp (by rwa [show a + (k - c) = a + k - c by omega] at hn)
    have a0 := ha.2.1
    by_cases j0 : j = 0
    · subst j0; simp at ej; omega
    by_cases j1 : j = 1
    · subst j1; simp at ej; exact ak ej
    · have := ha.2.2 k (((j-1 : Nat) : Int)*k) hk.1 (T.natMul hk.1 _)
        (by rw [ej, show ((j-1 : Nat) : Int) = (j:Int) - 1 by omega, Int.sub_mul, Int.one_mul]; omega)
      rcases this with h0 | h0
      · omega
      · have : (0:Int) < ((j-1 : Nat) : Int)*k := Int.mul_pos (by omega) kp
        omega
  obtain ⟨a1, a2, a3, h1, h2, h3, c1, k1, c2, k2, c3, k3, n12, n13, n23, cover⟩ :=
    residual3 five hc hk (by omega)
  obtain ⟨b1, b2, b3, perm, r12, r13, r23⟩ := order3 R (a1 := a1) (a2 := a2) (a3 := a3) two three
  have bAtom : T.Atom b1 ∧ b1 ≠ c ∧ b1 ≠ k ∧ T.Atom b2 ∧ b2 ≠ c ∧ b2 ≠ k ∧ T.Atom b3 ∧ b3 ≠ c ∧ b3 ≠ k := by
    rcases perm with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
      subst e1 e2 e3 <;> exact ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩
  obtain ⟨hb1, cb1, kb1, hb2, cb2, kb2, hb3, cb3, kb3⟩ := bAtom
  have bCover : ∀ a, T.Atom a → a ≠ c → a ≠ k → a = b1 ∨ a = b2 ∨ a = b3 := by
    intro a ha ac ak
    rcases cover a ha with e | e | e | e | e
    · exact absurd e ac
    · exact absurd e ak
    all_goals
      subst e
      rcases perm with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
        subst e1 e2 e3 <;> simp
  obtain ⟨p1, d1, e1, f1, q1⟩ := posAtomF t h cop b1 hb1 cb1 kb1
  obtain ⟨p2, d2, e2', f2, q2⟩ := posAtomF t h cop b2 hb2 cb2 kb2
  obtain ⟨p3, d3, e3', f3, q3⟩ := posAtomF t h cop b3 hb3 cb3 kb3
  let X : Nat → Nat := fun i => if i = 1 then p1 else if i = 2 then p2 else if i = 3 then p3 else 1
  let H : Nat → Nat := fun i => if i = 1 then d1 else if i = 2 then d2 else if i = 3 then d3 else 0
  have x0 : X 0 = 1 := by simp [X]
  have h0 : H 0 = 0 := by simp [H]
  have X1 : X 1 = p1 := by simp [X]
  have X2 : X 2 = p2 := by simp [X]
  have X3 : X 3 = p3 := by simp [X]
  have H1 : H 1 = d1 := by simp [H]
  have H2 : H 2 = d2 := by simp [H]
  have H3 : H 3 = d3 := by simp [H]
  have A : AtomItems T c k X H := by
    refine ⟨x0, h0, ?_, ?_, ?_⟩
    · intro i i1 i3
      rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl
      · rw [X1, H1, ← e1]; exact hb1
      · rw [X2, H2, ← e2']; exact hb2
      · rw [X3, H3, ← e3']; exact hb3
    · intro i i1 i3
      rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl
      · rw [X1, H1]; exact f1
      · rw [X2, H2]; exact f2
      · rw [X3, H3]; exact f3
    · intro a ha ac ak
      rcases bCover a ha ac ak with e | e | e
      · exact ⟨1, by omega, by omega, by rw [X1, H1, e, e1]⟩
      · exact ⟨2, by omega, by omega, by rw [X2, H2, e, e2']⟩
      · exact ⟨3, by omega, by omega, by rw [X3, H3, e, e3']⟩
  have I0 : Items X H 0 := ⟨x0, h0, fun i i1 i0 => absurd i0 (by omega)⟩
  have Hle : ∀ i, 1 ≤ i → i ≤ 3 → H i ≤ hW T c k (X i) := fun i i1 i3 => by rw [A.depth i i1 i3]; exact Nat.le_refl _
  have I1 : Items X H (0+1) := by
    refine chainStep hc hk lt cop W last l2 (by omega) I0 (fun i i1 i0 => absurd i0 (by omega))
      ?_ ?_ ?_ ?_ ?_ ?_ x0 h0
    · show T.Atom ((X 1 : Int)*c - (H 1 : Int)*k); rw [X1, H1, ← e1]; exact hb1
    · show (X 1 : Int)*c - (H 1 : Int)*k ≠ c; rw [X1, H1, ← e1]; exact cb1
    · show X 1 < k.toNat; rw [X1]; exact q1
    · show H 1 = hW T c k (X 1); rw [X1, H1]; exact f1
    · show T.mem ((X 1 : Int)*c - (H 1 : Int)*k + (k - c)); rw [X1, H1, ← e1]; exact plusE b1 hb1 cb1 kb1
    · show ∀ b, T.Atom b → b ≠ c → b ≠ k → T.mem ((X 1 : Int)*c - (H 1 : Int)*k + (k - c) - b) →
        ∃ i, 1 ≤ i ∧ i ≤ 0 ∧ b = (X i : Int)*c - (H i : Int)*k
      rw [X1, H1, ← e1]
      intro b hb bc bk r
      rcases bCover b hb bc bk with e | e | e <;> subst e
      · exact absurd r (self _)
      · exact absurd r r12
      · exact absurd r r13
  have I2 : Items X H (1+1) := by
    refine chainStep hc hk lt cop W last l2 (by omega) I1 (fun i i1 i3 => Hle i i1 (by omega))
      ?_ ?_ ?_ ?_ ?_ ?_ x0 h0
    · show T.Atom ((X 2 : Int)*c - (H 2 : Int)*k); rw [X2, H2, ← e2']; exact hb2
    · show (X 2 : Int)*c - (H 2 : Int)*k ≠ c; rw [X2, H2, ← e2']; exact cb2
    · show X 2 < k.toNat; rw [X2]; exact q2
    · show H 2 = hW T c k (X 2); rw [X2, H2]; exact f2
    · show T.mem ((X 2 : Int)*c - (H 2 : Int)*k + (k - c)); rw [X2, H2, ← e2']; exact plusE b2 hb2 cb2 kb2
    · show ∀ b, T.Atom b → b ≠ c → b ≠ k → T.mem ((X 2 : Int)*c - (H 2 : Int)*k + (k - c) - b) →
        ∃ i, 1 ≤ i ∧ i ≤ 1 ∧ b = (X i : Int)*c - (H i : Int)*k
      rw [X2, H2, ← e2']
      intro b hb bc bk r
      rcases bCover b hb bc bk with e | e | e
      · exact ⟨1, by omega, by omega, by rw [X1, H1, e, e1]⟩
      · subst e; exact absurd r (self _)
      · subst e; exact absurd r r23
  have I3 : Items X H (2+1) := by
    refine chainStep hc hk lt cop W last l2 (by omega) I2 (fun i i1 i3 => Hle i i1 (by omega))
      ?_ ?_ ?_ ?_ ?_ ?_ x0 h0
    · show T.Atom ((X 3 : Int)*c - (H 3 : Int)*k); rw [X3, H3, ← e3']; exact hb3
    · show (X 3 : Int)*c - (H 3 : Int)*k ≠ c; rw [X3, H3, ← e3']; exact cb3
    · show X 3 < k.toNat; rw [X3]; exact q3
    · show H 3 = hW T c k (X 3); rw [X3, H3]; exact f3
    · show T.mem ((X 3 : Int)*c - (H 3 : Int)*k + (k - c)); rw [X3, H3, ← e3']; exact plusE b3 hb3 cb3 kb3
    · show ∀ b, T.Atom b → b ≠ c → b ≠ k → T.mem ((X 3 : Int)*c - (H 3 : Int)*k + (k - c) - b) →
        ∃ i, 1 ≤ i ∧ i ≤ 2 ∧ b = (X i : Int)*c - (H i : Int)*k
      rw [X3, H3, ← e3']
      intro b hb bc bk r
      rcases bCover b hb bc bk with e | e | e
      · exact ⟨1, by omega, by omega, by rw [X1, H1, e, e1]⟩
      · exact ⟨2, by omega, by omega, by rw [X2, H2, e, e2']⟩
      · subst e; exact absurd r (self _)
  exact ⟨X, H, A, I3⟩

/-- **AlignedVisible107 holds unconditionally.** -/
theorem alignedVisible116N : AlignedVisible107 := alignedVisibleOfChain chainHyp116N

end P20.NS
