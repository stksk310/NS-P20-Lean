module

public import P20.SingleCell.Chk123

@[expose] public section

/-!
# E128 Chk128: a multi-layer version of the reflective checker of E123A (Chk123)

Rows carry a *formal value* in three coordinates (for E89: `F, p, r` or `F/2, p`), instead of a
side `p`/`q`.  A node is a signed sum of rows (plus an optional `+t-u` adjustment); its formal value
must be one of the listed targets (each known to be outside the semigroup), or a listed forbidden
adjustment.  Terms, edges, trees, cycles and `edgesOf` are reused from Chk123.
-/
namespace P20.Chk

structure V3 where
  f : Int
  p : Int
  r : Int
deriving DecidableEq, Repr

def V3.add (u v : V3) : V3 := ⟨u.f + v.f, u.p + v.p, u.r + v.r⟩
def V3.sub (u v : V3) : V3 := ⟨u.f - v.f, u.p - v.p, u.r - v.r⟩
def V3.zero : V3 := ⟨0, 0, 0⟩
def V3.dot (u b : V3) : Int := u.f * b.f + u.p * b.p + u.r * b.r

theorem V3.dot_add (u v b : V3) : (u.add v).dot b = u.dot b + v.dot b := by
  simp only [V3.add, V3.dot, Int.add_mul]; omega
theorem V3.dot_sub (u v b : V3) : (u.sub v).dot b = u.dot b - v.dot b := by
  simp only [V3.sub, V3.dot, Int.sub_mul]; omega
theorem V3.dot_zero (b : V3) : V3.zero.dot b = 0 := by simp [V3.zero, V3.dot]

structure Word8 where
  vec : V3
  inp : Nat
  co : List (Nat × Nat)

variable (atom val : Nat → Int) (bas : V3)

def rowForm8 (w : Word8) : List Term :=
  w.co.map (fun x => ⟨1, some x.2, x.1⟩) ++ [⟨-1, none, w.inp⟩]

def wordOK8 (w : Word8) : Prop :=
  w.vec.dot bas + atom w.inp = (w.co.map (fun x => val x.2 * atom x.1)).sum

theorem rowForm8_eval (w : Word8) (h : wordOK8 atom val bas w) :
    evalF atom val (rowForm8 w) = w.vec.dot bas := by
  unfold wordOK8 at h
  rw [rowForm8, evalF_append]
  have : evalF atom val (w.co.map (fun x => (⟨1, some x.2, x.1⟩ : Term))) =
      (w.co.map (fun x => val x.2 * atom x.1)).sum := by
    simp [evalF, evalT, List.map_map, Function.comp_def]
  rw [this]; simp [evalF, evalT]; omega

def dw8 : Word8 := ⟨V3.zero, 0, []⟩

def negRow8 (W : List Word8) : Option Nat → List Term
  | none => []
  | some i => negF (rowForm8 (W.getD i dw8))
def posRows8 (W : List Word8) : List Nat → List Term
  | [] => []
  | i :: r => rowForm8 (W.getD i dw8) ++ posRows8 W r
def nodeForm8 (W : List Word8) (neg : Option Nat) (pos : List Nat) (adj : Option (Nat × Nat)) :
    List Term := posRows8 W pos ++ negRow8 W neg ++ adjF adj

def posVec (W : List Word8) : List Nat → V3
  | [] => V3.zero
  | i :: r => (W.getD i dw8).vec.add (posVec W r)
def negVec (W : List Word8) : Option Nat → V3
  | none => V3.zero
  | some i => (W.getD i dw8).vec
def nodeVec (W : List Word8) (neg : Option Nat) (pos : List Nat) : V3 :=
  (posVec W pos).sub (negVec W neg)

def idxOK8 (W : List Word8) (neg : Option Nat) (pos : List Nat) : Bool :=
  pos.all (· < W.length) && (match neg with | none => true | some i => decide (i < W.length))

/-- The formal value of the node is a target, or a target-layer value with a forbidden `+t-u`. -/
def baseOK8 (W : List Word8) (T : List V3) (forb : List (V3 × Nat × Nat)) (neg : Option Nat)
    (pos : List Nat) (adj : Option (Nat × Nat)) : Bool :=
  idxOK8 W neg pos &&
  match adj with
  | none => T.contains (nodeVec W neg pos)
  | some (t, u) => forb.contains (nodeVec W neg pos, t, u)

variable (W : List Word8) (T : List V3) (forb : List (V3 × Nat × Nat))

mutual
def checkT8 (cs : List Edge) : Tree → Bool
  | .node neg pos adj kids cyc =>
    baseOK8 W T forb neg pos adj && (nodeForm8 W neg pos adj).all goodT &&
    [0, 1, 2, 3, 4].all (covers cs (nodeForm8 W neg pos adj) kids cyc) &&
    checkL8 cs (nodeForm8 W neg pos adj) kids
def checkL8 (cs : List Edge) (f : List Term) : List (Nat × Tree) → Bool
  | [] => true
  | (c, t) :: r => checkT8 (cs ++ edgesOf f c) t && checkL8 cs f r
end

theorem posRows8_eval (hw : ∀ i, i < W.length → wordOK8 atom val bas (W.getD i dw8)) :
    ∀ pos : List Nat, pos.all (· < W.length) = true →
      evalF atom val (posRows8 W pos) = (posVec W pos).dot bas := by
  intro pos
  induction pos with
  | nil => intro _; simp [posRows8, posVec, evalF, V3.dot_zero]
  | cons i r ih =>
    intro h
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [posRows8, evalF_append, rowForm8_eval atom val bas _ (hw i h.1), ih h.2, posVec, V3.dot_add]

theorem node8_eval (hw : ∀ i, i < W.length → wordOK8 atom val bas (W.getD i dw8))
    (neg : Option Nat) (pos : List Nat) (adj : Option (Nat × Nat)) (hi : idxOK8 W neg pos = true) :
    evalF atom val (nodeForm8 W neg pos adj) =
      (nodeVec W neg pos).dot bas + evalF atom val (adjF adj) := by
  unfold idxOK8 at hi
  simp only [Bool.and_eq_true] at hi
  rw [nodeForm8, evalF_append, evalF_append, posRows8_eval atom val bas W hw pos hi.1, nodeVec,
    V3.dot_sub]
  have : evalF atom val (negRow8 W neg) = - (negVec W neg).dot bas := by
    cases neg with
    | none => simp [negRow8, negVec, evalF, V3.dot_zero]
    | some i =>
      simp at hi
      rw [negRow8, evalF_neg, rowForm8_eval atom val bas _ (hw i hi.2)]
      simp [negVec]
  rw [this]; omega

theorem checkL8_mem (cs : List Edge) (f : List Term) :
    ∀ (kids : List (Nat × Tree)) (c : Nat), checkL8 W T forb cs f kids = true →
      kids.any (·.1 == c) = true → ∃ t, checkT8 W T forb (cs ++ edgesOf f c) t = true ∧
        sizeOf t < sizeOf kids := by
  intro kids
  induction kids with
  | nil => intro c _ h; simp at h
  | cons x r ih =>
    intro c hc ha
    obtain ⟨c', t⟩ := x
    simp only [checkL8, Bool.and_eq_true] at hc
    by_cases e : c' = c
    · subst e; exact ⟨t, hc.1, by simp; omega⟩
    · obtain ⟨x, hx, hxc⟩ := List.any_eq_true.mp ha
      rcases List.mem_cons.mp hx with rfl|hx'
      · simp at hxc; exact absurd hxc e
      · obtain ⟨t', h1, h2⟩ := ih c hc.2 (List.any_eq_true.mpr ⟨x, hx', hxc⟩)
        exact ⟨t', h1, by simp; omega⟩

section Sound
variable (M : Int → Prop) (h0 : M 0) (hadd : ∀ a b, M a → M b → M (a + b))
  (hT : ∀ t ∈ T, ¬ M (t.dot bas))
  (hforb : ∀ x ∈ forb, ¬ M (x.1.dot bas + atom x.2.1 - atom x.2.2))
  (hat : ∀ c, c < 5 → M (atom c))
  (hw : ∀ i, i < W.length → wordOK8 atom val bas (W.getD i dw8))
  (hz : val 0 = 0) (hv : ∀ v, v ≠ 0 → val v ≥ 1)

include hT hforb hw in
theorem base8_notMem (neg : Option Nat) (pos : List Nat) (adj : Option (Nat × Nat))
    (hb : baseOK8 W T forb neg pos adj = true) : ¬ M (evalF atom val (nodeForm8 W neg pos adj)) := by
  unfold baseOK8 at hb
  simp only [Bool.and_eq_true] at hb
  rw [node8_eval atom val bas W hw neg pos adj hb.1]
  cases adj with
  | none =>
    simp only [List.contains_iff_mem] at hb
    have := hT _ hb.2
    simpa [adjF, evalF] using this
  | some tu =>
    obtain ⟨t, u⟩ := tu
    have ea : evalF atom val (adjF (some (t, u))) = atom t - atom u := by
      simp [adjF, evalF, evalT]; omega
    rw [ea]
    simp only [List.contains_iff_mem] at hb
    have := hforb _ hb.2
    simp only at this
    intro m; apply this
    have e : (nodeVec W neg pos).dot bas + (atom t - atom u) =
      (nodeVec W neg pos).dot bas + atom t - atom u := by omega
    rw [← e]; exact m

include h0 hadd hT hforb hat hw hz hv in
theorem checkT8_sound : ∀ (t : Tree) (cs : List Edge), (∀ e ∈ cs, edgeOK val e) →
    checkT8 W T forb cs t = true → False
  | .node neg pos adj kids cyc, cs, hcs, h => by
    simp only [checkT8, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨hb, hg⟩, hcov⟩, hk⟩ := h
    have nm := base8_notMem atom val bas W T forb M hT hforb hw neg pos adj hb
    obtain ⟨c, hc5, hneg⟩ := someNeg atom val M h0 hadd hat _ hg nm
    have hcv := hcov c (by simp; omega)
    simp only [covers, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hcv
    obtain ⟨⟨hn, hpv⟩, hkc⟩ := hcv
    have he := edgesOf_sound val _ hg c hz (fun u hu => hv u (by have := hpv u hu; simpa using this))
      hn hneg
    have hcs' : ∀ e ∈ cs ++ edgesOf (nodeForm8 W neg pos adj) c, edgeOK val e := by
      intro e m; rcases List.mem_append.mp m with m|m
      · exact hcs e m
      · exact he e m
    rcases hkc with hkid|hcy
    · obtain ⟨t, ht, _⟩ := checkL8_mem W T forb cs _ kids c hk hkid
      exact checkT8_sound t _ hcs' ht
    · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hcy
      obtain ⟨x, _, rfl, hx⟩ := hcy
      exact cycOK_sound val _ hcs' x.2 hx
termination_by t => sizeOf t
decreasing_by all_goals (simp_wf; omega)
end Sound

/-! ## Edges kept per axis (faster cycle checks) -/

def addAt (cs : List (List Edge)) (c : Nat) (es : List Edge) : List (List Edge) :=
  cs.set c (cs.getD c [] ++ es)

def coversA (cs : List (List Edge)) (f : List Term) (kids : List (Nat × Tree))
    (cyc : List (Nat × List Nat)) (c : Nat) : Bool :=
  decide ((negV f c).length ≤ 1) && (posV f c).all (· != 0) &&
  (kids.any (·.1 == c) || cyc.any (fun x => x.1 == c && cycOK (cs.getD c [] ++ edgesOf f c) x.2))

mutual
def checkA (cs : List (List Edge)) : Tree → Bool
  | .node neg pos adj kids cyc =>
    baseOK8 W T forb neg pos adj && (nodeForm8 W neg pos adj).all goodT &&
    [0, 1, 2, 3, 4].all (coversA cs (nodeForm8 W neg pos adj) kids cyc) &&
    checkLA cs (nodeForm8 W neg pos adj) kids
def checkLA (cs : List (List Edge)) (f : List Term) : List (Nat × Tree) → Bool
  | [] => true
  | (c, t) :: r => checkA (addAt cs c (edgesOf f c)) t && checkLA cs f r
end

def AllOK (cs : List (List Edge)) : Prop := ∀ l ∈ cs, ∀ e ∈ l, edgeOK val e

theorem getD_ok (cs : List (List Edge)) (h : AllOK val cs) (c : Nat) : ∀ e ∈ cs.getD c [], edgeOK val e := by
  intro e he
  rw [List.getD_eq_getElem?_getD] at he
  by_cases hc : c < cs.length
  · rw [List.getElem?_eq_getElem hc] at he
    exact h _ (List.getElem_mem hc) e he
  · rw [List.getElem?_eq_none (by omega)] at he; simp at he

theorem addAt_ok (cs : List (List Edge)) (h : AllOK val cs) (c : Nat) (es : List Edge)
    (hes : ∀ e ∈ es, edgeOK val e) : AllOK val (addAt cs c es) := by
  intro l hl e he
  unfold addAt at hl
  rcases List.mem_or_eq_of_mem_set hl with m|rfl
  · exact h l m e he
  · rcases List.mem_append.mp he with m|m
    · exact getD_ok val cs h c e m
    · exact hes e m

theorem checkLA_mem (cs : List (List Edge)) (f : List Term) :
    ∀ (kids : List (Nat × Tree)) (c : Nat), checkLA W T forb cs f kids = true →
      kids.any (·.1 == c) = true → ∃ t, checkA W T forb (addAt cs c (edgesOf f c)) t = true ∧
        sizeOf t < sizeOf kids := by
  intro kids
  induction kids with
  | nil => intro c _ h; simp at h
  | cons x r ih =>
    intro c hc ha
    obtain ⟨c', t⟩ := x
    simp only [checkLA, Bool.and_eq_true] at hc
    by_cases e : c' = c
    · subst e; exact ⟨t, hc.1, by simp; omega⟩
    · obtain ⟨x, hx, hxc⟩ := List.any_eq_true.mp ha
      rcases List.mem_cons.mp hx with rfl|hx'
      · simp at hxc; exact absurd hxc e
      · obtain ⟨t', h1, h2⟩ := ih c hc.2 (List.any_eq_true.mpr ⟨x, hx', hxc⟩)
        exact ⟨t', h1, by simp; omega⟩

section SoundA
variable (M : Int → Prop) (h0 : M 0) (hadd : ∀ a b, M a → M b → M (a + b))
  (hT : ∀ t ∈ T, ¬ M (t.dot bas))
  (hforb : ∀ x ∈ forb, ¬ M (x.1.dot bas + atom x.2.1 - atom x.2.2))
  (hat : ∀ c, c < 5 → M (atom c))
  (hw : ∀ i, i < W.length → wordOK8 atom val bas (W.getD i dw8))
  (hz : val 0 = 0) (hv : ∀ v, v ≠ 0 → val v ≥ 1)

include h0 hadd hT hforb hat hw hz hv in
theorem checkA_sound : ∀ (t : Tree) (cs : List (List Edge)), AllOK val cs →
    checkA W T forb cs t = true → False
  | .node neg pos adj kids cyc, cs, hcs, h => by
    simp only [checkA, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨hb, hg⟩, hcov⟩, hk⟩ := h
    have nm := base8_notMem atom val bas W T forb M hT hforb hw neg pos adj hb
    obtain ⟨c, hc5, hneg⟩ := someNeg atom val M h0 hadd hat _ hg nm
    have hcv := hcov c (by simp; omega)
    simp only [coversA, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hcv
    obtain ⟨⟨hn, hpv⟩, hkc⟩ := hcv
    have he := edgesOf_sound val _ hg c hz (fun u hu => hv u (by have := hpv u hu; simpa using this))
      hn hneg
    rcases hkc with hkid|hcy
    · obtain ⟨t, ht, _⟩ := checkLA_mem W T forb cs _ kids c hk hkid
      exact checkA_sound t _ (addAt_ok val cs hcs c _ he) ht
    · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hcy
      obtain ⟨x, _, rfl, hx⟩ := hcy
      have hcs' : ∀ e ∈ cs.getD x.1 [] ++ edgesOf (nodeForm8 W neg pos adj) x.1, edgeOK val e := by
        intro e m; rcases List.mem_append.mp m with m|m
        · exact getD_ok val cs hcs _ e m
        · exact he e m
      exact cycOK_sound val _ hcs' x.2 hx
termination_by t => sizeOf t
decreasing_by all_goals (simp_wf; omega)
end SoundA
end P20.Chk
