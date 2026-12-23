module


@[expose] public section

/-! Reflective checker for the E88-style coefficient certificates (no semigroup dependency). -/
namespace P20.Chk

/-- A term `k * x * atom c`, where `x` is the value of variable `v` or `1` for `none`. -/
structure Term where
  k : Int
  v : Option Nat
  c : Nat

structure Word where
  side : Bool
  inp : Nat
  co : List (Nat × Nat)

structure Edge where
  src : Nat
  dst : Nat
  w : Int

inductive Tree where
  | node (neg : Option Nat) (pos : List Nat) (adj : Option (Nat × Nat))
      (kids : List (Nat × Tree)) (cycles : List (Nat × List Nat)) : Tree

variable (atom val : Nat → Int)

def evalT (t : Term) : Int := t.k * (match t.v with | none => 1 | some v => val v) * atom t.c
def evalF (f : List Term) : Int := (f.map (evalT atom val)).sum
def coefT (c : Nat) (t : Term) : Int :=
  if t.c = c then t.k * (match t.v with | none => 1 | some v => val v) else 0
def coefF (f : List Term) (c : Nat) : Int := (f.map (coefT val c)).sum

def sideVal (p q : Int) (s : Bool) : Int := if s then q else p

def rowForm (w : Word) : List Term :=
  w.co.map (fun x => ⟨1, some x.2, x.1⟩) ++ [⟨-1, none, w.inp⟩]

def negF (f : List Term) : List Term := f.map (fun t => ⟨-t.k, t.v, t.c⟩)

def wordOK (p q : Int) (w : Word) : Prop :=
  sideVal p q w.side + atom w.inp = (w.co.map (fun x => val x.2 * atom x.1)).sum

theorem sum_map_add {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.sum_cons, ih]; omega

theorem sumApp (l m : List Int) : (l ++ m).sum = l.sum + m.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.sum_cons, ih]; omega

theorem evalF_append (f g : List Term) : evalF atom val (f ++ g) = evalF atom val f + evalF atom val g := by
  simp only [evalF, List.map_append]; exact sumApp _ _

theorem evalF_neg (f : List Term) : evalF atom val (negF f) = - evalF atom val f := by
  induction f with
  | nil => simp [evalF, negF]
  | cons t f ih =>
    simp only [evalF, negF, List.map_cons, List.sum_cons] at *
    rw [ih]; simp [evalT, Int.neg_mul]; omega

theorem rowForm_eval (p q : Int) (w : Word) (h : wordOK atom val p q w) :
    evalF atom val (rowForm w) = sideVal p q w.side := by
  unfold wordOK at h
  rw [rowForm, evalF_append]
  have : evalF atom val (w.co.map (fun x => (⟨1, some x.2, x.1⟩ : Term))) =
      (w.co.map (fun x => val x.2 * atom x.1)).sum := by
    simp [evalF, evalT, List.map_map, Function.comp_def]
  rw [this]; simp [evalF, evalT]; omega

/-- Decomposition of a form along the five atoms. -/
theorem evalF_coef (f : List Term) (hc : ∀ t ∈ f, t.c < 5) :
    evalF atom val f = coefF val f 0 * atom 0 + coefF val f 1 * atom 1 + coefF val f 2 * atom 2 +
      coefF val f 3 * atom 3 + coefF val f 4 * atom 4 := by
  induction f with
  | nil => simp [evalF, coefF]
  | cons t f ih =>
    have h1 := hc t (by simp)
    have ih' := ih (fun s hs => hc s (by simp [hs]))
    simp only [evalF, coefF, List.map_cons, List.sum_cons] at *
    rw [ih']
    unfold evalT coefT
    have : t.c = 0 ∨ t.c = 1 ∨ t.c = 2 ∨ t.c = 3 ∨ t.c = 4 := by omega
    rcases this with h|h|h|h|h <;> simp [h, Int.add_mul] <;> omega


/-! ## Coordinates and difference constraints -/

def cst (f : List Term) (c : Nat) : Int :=
  ((f.filter (fun t => t.c == c && t.v.isNone)).map (·.k)).sum
def posV (f : List Term) (c : Nat) : List Nat :=
  f.filterMap (fun t => if t.c == c && t.k == 1 then t.v else none)
def negV (f : List Term) (c : Nat) : List Nat :=
  f.filterMap (fun t => if t.c == c && t.k == -1 then t.v else none)
def goodT (t : Term) : Bool := t.c < 5 && (t.v.isNone || t.k == 1 || t.k == -1)

theorem coef_split (f : List Term) (hg : ∀ t ∈ f, goodT t = true) (c : Nat) :
    coefF val f c = cst f c + ((posV f c).map val).sum - ((negV f c).map val).sum := by
  induction f with
  | nil => simp [coefF, cst, posV, negV]
  | cons t f ih =>
    have ht := hg t (by simp)
    have ih' := ih (fun s hs => hg s (by simp [hs]))
    simp only [coefF, List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih']
    unfold goodT at ht
    simp only [cst, posV, negV, List.filter_cons, List.filterMap_cons]
    rcases t with ⟨k, v, tc⟩
    by_cases hc : tc = c
    · subst hc
      rcases v with _|v
      · simp [coefT]; omega
      · simp at ht
        rcases ht.2 with h|h
        · subst h; simp [coefT]; omega
        · subst h; simp [coefT]; omega
    · have : (tc == c) = false := by simp [hc]
      simp [coefT, hc, this]

def edgeOK (e : Edge) : Prop := val e.dst ≥ val e.src + e.w

def hd : List Nat → Nat
  | [] => 0
  | a :: _ => a

def edgesOf (f : List Term) (c : Nat) : List Edge :=
  if (posV f c).length = 0 then [⟨0, hd (negV f c), cst f c + 1⟩]
  else (posV f c).map (fun u => ⟨u, hd (negV f c), cst f c + ((posV f c).length : Int)⟩)

theorem sum_ge_length (L : List Nat) (h : ∀ u ∈ L, val u ≥ 1) : (L.map val).sum ≥ L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := h a (by simp)
    have := ih (fun u m => h u (by simp [m]))
    simp; omega

theorem sum_ge_len (L : List Nat) (h : ∀ u ∈ L, val u ≥ 1) :
    ∀ u ∈ L, (L.map val).sum ≥ val u + (L.length - 1) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    intro u hu
    have ha := h a (by simp)
    have hL : ∀ u ∈ L, val u ≥ 1 := fun u m => h u (by simp [m])
    have tot := sum_ge_length val L hL
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rcases List.mem_cons.mp hu with rfl|m
    · push_cast; omega
    · have := ih hL u m; push_cast; omega

theorem edgesOf_sound (f : List Term) (hg : ∀ t ∈ f, goodT t = true) (c : Nat)
    (hz : val 0 = 0) (hpos : ∀ u ∈ posV f c, val u ≥ 1) (hn : (negV f c).length ≤ 1)
    (neg : coefF val f c < 0) : ∀ e ∈ edgesOf f c, edgeOK val e := by
  rw [coef_split val f hg] at neg
  have hneg : ((negV f c).map val).sum = val (hd (negV f c)) := by
    match negV f c, hn with
    | [], _ => simp [hd, hz]
    | [v], _ => simp [hd]
    | _ :: _ :: _, hn => simp at hn
  rw [hneg] at neg
  intro e he
  unfold edgesOf at he
  unfold edgeOK
  by_cases h0 : (posV f c).length = 0
  · simp only [h0, if_true, List.mem_singleton] at he
    subst he
    have : posV f c = [] := List.eq_nil_of_length_eq_zero h0
    simp [this] at neg; simp [hz]; omega
  · simp only [h0, if_false, List.mem_map] at he
    obtain ⟨u, hu, rfl⟩ := he
    have := sum_ge_len val (posV f c) hpos u hu
    simp; omega

/-- Path weights along a vertex list, taking the best edge for each step. -/
def best (cs : List Edge) (a b : Nat) : Option Int :=
  (cs.filter (fun e => e.src == a && e.dst == b)).foldl
    (fun m e => match m with | none => some e.w | some x => some (max x e.w)) none

def lst : Nat → List Nat → Nat
  | a, [] => a
  | _, b :: r => lst b r

def pathW (cs : List Edge) : Nat → List Nat → Option Int
  | _, [] => some 0
  | a, b :: r => match best cs a b, pathW cs b r with
    | some x, some y => some (x + y)
    | _, _ => none

def cycOK (cs : List Edge) : List Nat → Bool
  | [] => false
  | a :: r => match pathW cs a r with
    | some w => lst a r == a && decide (1 ≤ w)
    | none => false

theorem best_sound (cs : List Edge) (hcs : ∀ e ∈ cs, edgeOK val e) (a b : Nat) (x : Int)
    (h : best cs a b = some x) : val b ≥ val a + x := by
  unfold best at h
  have key : ∀ (L : List Edge) (m : Option Int),
      (∀ e ∈ L, e.src = a ∧ e.dst = b ∧ edgeOK val e) →
      (∀ y, m = some y → val b ≥ val a + y) →
      ∀ y, L.foldl (fun m e => match m with | none => some e.w | some x => some (max x e.w)) m
        = some y → val b ≥ val a + y := by
    intro L
    induction L with
    | nil => intro m _ hm y h; exact hm y h
    | cons e L ih =>
      intro m hL hm y h
      have he := hL e (by simp)
      apply ih _ (fun e' m' => hL e' (by simp [m'])) _ y h
      intro y' hy'
      unfold edgeOK at he
      rcases he with ⟨hs, hd, he⟩
      rw [hs, hd] at he
      cases m with
      | none => simp at hy'; omega
      | some x0 =>
        simp at hy'
        have := hm x0 rfl
        rw [← hy']
        rcases Int.le_total x0 e.w with h1|h1
        · rw [Int.max_eq_right h1]; omega
        · rw [Int.max_eq_left h1]; omega
  apply key _ none _ (by simp) x h
  intro e he
  simp at he
  exact ⟨he.2.1, he.2.2, hcs e he.1⟩

theorem pathW_sound (cs : List Edge) (hcs : ∀ e ∈ cs, edgeOK val e) :
    ∀ (l : List Nat) (a : Nat) (w : Int), pathW cs a l = some w → val (lst a l) ≥ val a + w := by
  intro l
  induction l with
  | nil => intro a w h; simp [pathW] at h; subst h; simp [lst]
  | cons b r ih =>
    intro a w h
    simp only [pathW] at h
    split at h
    · rename_i x y hx hy
      simp at h
      have h1 := best_sound val cs hcs a b x hx
      have h2 := ih b y hy
      simp only [lst]
      omega
    · simp at h

theorem cycOK_sound (cs : List Edge) (hcs : ∀ e ∈ cs, edgeOK val e) (l : List Nat)
    (h : cycOK cs l = true) : False := by
  match l, h with
  | [], h => simp [cycOK] at h
  | a :: r, h =>
    simp only [cycOK] at h
    split at h
    · rename_i w hw
      simp at h
      have := pathW_sound val cs hcs r a w hw
      rw [h.1] at this
      omega
    · simp at h


/-! ## Nodes -/

def dw : Word := ⟨false, 0, []⟩

def adjF : Option (Nat × Nat) → List Term
  | none => []
  | some (t, u) => [⟨1, none, t⟩, ⟨-1, none, u⟩]

def negRow (W : List Word) : Option Nat → List Term
  | none => []
  | some i => negF (rowForm (W.getD i dw))

def posRows (W : List Word) : List Nat → List Term
  | [] => []
  | i :: r => rowForm (W.getD i dw) ++ posRows W r

def nodeForm (W : List Word) (neg : Option Nat) (pos : List Nat) (adj : Option (Nat × Nat)) :
    List Term := posRows W pos ++ negRow W neg ++ adjF adj

def cnt (W : List Word) (s : Bool) : List Nat → Int
  | [] => 0
  | i :: r => (if (W.getD i dw).side == s then 1 else 0) + cnt W s r

def negCnt (W : List Word) (s : Bool) : Option Nat → Int
  | none => 0
  | some i => if (W.getD i dw).side == s then 1 else 0

def idxOK (W : List Word) (neg : Option Nat) (pos : List Nat) : Bool :=
  pos.all (· < W.length) && (match neg with | none => true | some i => decide (i < W.length))

/-- Which value the node represents: `p`, `q`, `p+q`, or `p+t-u` / `q+t-u` from the list. -/
def baseOK (W : List Word) (forb : List (Bool × Nat × Nat)) (neg : Option Nat) (pos : List Nat)
    (adj : Option (Nat × Nat)) : Bool :=
  let np := cnt W false pos - negCnt W false neg
  let nq := cnt W true pos - negCnt W true neg
  idxOK W neg pos &&
  match adj with
  | none => (np == 1 && nq == 0) || (np == 0 && nq == 1) || (np == 1 && nq == 1)
  | some (t, u) => (np == 1 && nq == 0 && forb.contains (false, t, u)) ||
      (np == 0 && nq == 1 && forb.contains (true, t, u))

variable (W : List Word) (forb : List (Bool × Nat × Nat))

def covers (cs : List Edge) (f : List Term) (kids : List (Nat × Tree))
    (cyc : List (Nat × List Nat)) (c : Nat) : Bool :=
  decide ((negV f c).length ≤ 1) && (posV f c).all (· != 0) &&
  (kids.any (·.1 == c) || cyc.any (fun x => x.1 == c && cycOK (cs ++ edgesOf f c) x.2))

mutual
def checkT (cs : List Edge) : Tree → Bool
  | .node neg pos adj kids cyc =>
    baseOK W forb neg pos adj && (nodeForm W neg pos adj).all goodT &&
    [0, 1, 2, 3, 4].all (covers cs (nodeForm W neg pos adj) kids cyc) &&
    checkL cs (nodeForm W neg pos adj) kids
def checkL (cs : List Edge) (f : List Term) : List (Nat × Tree) → Bool
  | [] => true
  | (c, t) :: r => checkT (cs ++ edgesOf f c) t && checkL cs f r
end

/-! ## Semantics of a node -/

theorem posRows_eval (p q : Int) (hw : ∀ i, i < W.length → wordOK atom val p q (W.getD i dw)) :
    ∀ pos : List Nat, pos.all (· < W.length) = true →
      evalF atom val (posRows W pos) = cnt W false pos * p + cnt W true pos * q := by
  intro pos
  induction pos with
  | nil => intro _; simp [posRows, cnt, evalF]
  | cons i r ih =>
    intro h
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [posRows, evalF_append, rowForm_eval atom val p q _ (hw i h.1), ih h.2]
    simp only [cnt, sideVal]
    cases (W.getD i dw).side <;> simp [Int.add_mul] <;> omega

theorem node_eval (p q : Int) (hw : ∀ i, i < W.length → wordOK atom val p q (W.getD i dw))
    (neg : Option Nat) (pos : List Nat) (adj : Option (Nat × Nat)) (hi : idxOK W neg pos = true) :
    evalF atom val (nodeForm W neg pos adj) =
      (cnt W false pos - negCnt W false neg) * p + (cnt W true pos - negCnt W true neg) * q +
      evalF atom val (adjF adj) := by
  unfold idxOK at hi
  simp only [Bool.and_eq_true] at hi
  rw [nodeForm, evalF_append, evalF_append, posRows_eval atom val W p q hw pos hi.1]
  have : evalF atom val (negRow W neg) = - (negCnt W false neg * p + negCnt W true neg * q) := by
    cases neg with
    | none => simp [negRow, negCnt, evalF]
    | some i =>
      simp at hi
      rw [negRow, evalF_neg, rowForm_eval atom val p q _ (hw i hi.2)]
      simp only [negCnt, sideVal]
      cases (W.getD i dw).side <;> simp
  rw [this, Int.sub_mul, Int.sub_mul]; omega


/-! ## Soundness -/

section Sound
variable (M : Int → Prop) (h0 : M 0) (hadd : ∀ a b, M a → M b → M (a + b))

include h0 hadd in
theorem natMem {a : Int} (ha : M a) : ∀ n : Nat, M ((n : Int) * a)
  | 0 => by simpa using h0
  | n + 1 => by
    have := hadd _ _ (natMem ha n) ha
    rw [show ((n + 1 : Nat) : Int) * a = (n : Int) * a + a by push_cast; rw [Int.add_mul, Int.one_mul]]
    exact this

include h0 hadd in
theorem intMem {a n : Int} (ha : M a) (hn : 0 ≤ n) : M (n * a) := by
  have := natMem M h0 hadd ha n.toNat
  rwa [Int.toNat_of_nonneg hn] at this

variable (p q : Int) (np : ¬ M p) (nq : ¬ M q) (nF : ¬ M (p + q))
  (hforb : ∀ x ∈ forb, ¬ M (sideVal p q x.1 + atom x.2.1 - atom x.2.2))
  (hat : ∀ c, c < 5 → M (atom c))
  (hw : ∀ i, i < W.length → wordOK atom val p q (W.getD i dw))
  (hz : val 0 = 0) (hv : ∀ v, v ≠ 0 → val v ≥ 1)

include np nq nF hforb hw in
theorem base_notMem (neg : Option Nat) (pos : List Nat) (adj : Option (Nat × Nat))
    (hb : baseOK W forb neg pos adj = true) : ¬ M (evalF atom val (nodeForm W neg pos adj)) := by
  unfold baseOK at hb
  simp only [Bool.and_eq_true] at hb
  rw [node_eval atom val W p q hw neg pos adj hb.1]
  generalize cnt W false pos - negCnt W false neg = a at hb
  generalize cnt W true pos - negCnt W true neg = b at hb
  cases adj with
  | none =>
    simp [adjF, evalF] at hb ⊢
    rcases hb.2 with (⟨h1, h2⟩|⟨h1, h2⟩)|⟨h1, h2⟩ <;> subst h1 <;> subst h2 <;> simpa
  | some tu =>
    obtain ⟨t, u⟩ := tu
    have ea : evalF atom val (adjF (some (t, u))) = atom t - atom u := by
      simp [adjF, evalF, evalT]; omega
    rw [ea]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hb
    rcases hb.2 with ⟨⟨h1, h2⟩, h3⟩|⟨⟨h1, h2⟩, h3⟩
    · have := hforb _ h3
      simp [sideVal] at this
      rw [h1, h2]; intro m
      exact this (by have e : (1:Int) * p + 0 * q + (atom t - atom u) = p + atom t - atom u := by omega
                     rw [← e]; exact m)
    · have := hforb _ h3
      simp [sideVal] at this
      rw [h1, h2]; intro m
      exact this (by have e : (0:Int) * p + 1 * q + (atom t - atom u) = q + atom t - atom u := by omega
                     rw [← e]; exact m)

include h0 hadd hat in
theorem someNeg (f : List Term) (hg : ∀ t ∈ f, goodT t = true) (nm : ¬ M (evalF atom val f)) :
    ∃ c, c < 5 ∧ coefF val f c < 0 := by
  apply Classical.byContradiction
  intro h
  have g : ∀ c, c < 5 → 0 ≤ coefF val f c := fun c hc =>
    Int.not_lt.mp (fun l => h ⟨c, hc, l⟩)
  apply nm
  rw [evalF_coef atom val f (fun t ht => by have := hg t ht; unfold goodT at this; simp at this; exact this.1)]
  exact hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (intMem M h0 hadd (hat 0 (by omega)) (g 0 (by omega)))
    (intMem M h0 hadd (hat 1 (by omega)) (g 1 (by omega))))
    (intMem M h0 hadd (hat 2 (by omega)) (g 2 (by omega))))
    (intMem M h0 hadd (hat 3 (by omega)) (g 3 (by omega))))
    (intMem M h0 hadd (hat 4 (by omega)) (g 4 (by omega)))

theorem checkL_mem (cs : List Edge) (f : List Term) :
    ∀ (kids : List (Nat × Tree)) (c : Nat), checkL W forb cs f kids = true →
      kids.any (·.1 == c) = true → ∃ t, checkT W forb (cs ++ edgesOf f c) t = true ∧
        sizeOf t < sizeOf kids := by
  intro kids
  induction kids with
  | nil => intro c _ h; simp at h
  | cons x r ih =>
    intro c hc ha
    obtain ⟨c', t⟩ := x
    simp only [checkL, Bool.and_eq_true] at hc
    by_cases e : c' = c
    · subst e; exact ⟨t, hc.1, by simp; omega⟩
    · obtain ⟨x, hx, hxc⟩ := List.any_eq_true.mp ha
      rcases List.mem_cons.mp hx with rfl|hx'
      · simp at hxc; exact absurd hxc e
      · obtain ⟨t', h1, h2⟩ := ih c hc.2 (List.any_eq_true.mpr ⟨x, hx', hxc⟩)
        exact ⟨t', h1, by simp; omega⟩

include h0 hadd np nq nF hforb hat hw hz hv in
theorem checkT_sound : ∀ (t : Tree) (cs : List Edge), (∀ e ∈ cs, edgeOK val e) →
    checkT W forb cs t = true → False
  | .node neg pos adj kids cyc, cs, hcs, h => by
    simp only [checkT, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨hb, hg⟩, hcov⟩, hk⟩ := h
    have nm := base_notMem atom val W forb M p q np nq nF hforb hw neg pos adj hb
    obtain ⟨c, hc5, hneg⟩ := someNeg atom val M h0 hadd hat _ hg nm
    have hcv := hcov c (by simp; omega)
    simp only [covers, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hcv
    obtain ⟨⟨hn, hpv⟩, hkc⟩ := hcv
    have he := edgesOf_sound val _ hg c hz (fun u hu => hv u (by have := hpv u hu; simpa using this))
      hn hneg
    have hcs' : ∀ e ∈ cs ++ edgesOf (nodeForm W neg pos adj) c, edgeOK val e := by
      intro e m; rcases List.mem_append.mp m with m|m
      · exact hcs e m
      · exact he e m
    rcases hkc with hkid|hcy
    · obtain ⟨t, ht, _⟩ := checkL_mem W forb cs _ kids c hk hkid
      exact checkT_sound t _ hcs' ht
    · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hcy
      obtain ⟨x, _, rfl, hx⟩ := hcy
      exact cycOK_sound val _ hcs' x.2 hx
termination_by t => sizeOf t
decreasing_by all_goals (simp_wf; omega)

end Sound
end P20.Chk
