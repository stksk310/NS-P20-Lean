module

public import P20.Fast.PairSound
public import P20.Fast.Chain
public import P20.TwoColour.Lists128

@[expose] public section

/-!
# The two-colour chain checkers are sound

`partK_sound : partK … = true → partOK … = true` and `midsK_sound : (midsK … && coverM …) = true → groupOK … = true`.
-/
noncomputable section

namespace P20.Fast202
open P20.Chk

theorem bor (a b : Bool) : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = (a || b) := by cases a <;> rfl

/-- `m` is the mask of the letters `ws` -/
def MB (m : Nat) (ws : List Nat) : Prop := m < 32 ∧ ∀ c < 5, noB m (2 ^ c) = !ws.contains c

/-- `code` describes row `i` -/
def RR (W : List Word8) (i code : Nat) : Prop :=
  ∃ l h ws, i < W.length ∧ W.getD i dw8 = ⟨lay l, h, ws.map fun a => (a, var8 i a)⟩ ∧ l < 4 ∧ h < 5 ∧ ws.Nodup ∧
    (∀ a ∈ ws, a < 5) ∧ Nat.div code 32 = 5 * l + h ∧ MB (Nat.mod code 32) ws

/-! ### coordinates of a row -/
def lets (k : Int) (i : Nat) (ws : List Nat) : List Term := ws.map fun a => ⟨k, some (var8 i a), a⟩

theorem row_split (v : V3) (h i : Nat) (ws : List Nat) :
    rowForm8 ⟨v, h, ws.map fun a => (a, var8 i a)⟩ = lets 1 i ws ++ [⟨-1, none, h⟩] := by
  simp [rowForm8, lets, List.map_map, Function.comp_def]
theorem neg_split (v : V3) (h i : Nat) (ws : List Nat) :
    negF (rowForm8 ⟨v, h, ws.map fun a => (a, var8 i a)⟩) = lets (-1) i ws ++ [⟨1, none, h⟩] := by
  simp [row_split, negF, lets, List.map_map, Function.comp_def]

theorem posV_app (f g : List Term) (c : Nat) : posV (f ++ g) c = posV f c ++ posV g c := by simp [posV, List.filterMap_append]
theorem negV_app (f g : List Term) (c : Nat) : negV (f ++ g) c = negV f c ++ negV g c := by simp [negV, List.filterMap_append]
theorem cst_app (f g : List Term) (c : Nat) : cst (f ++ g) c = cst f c + cst g c := by
  simp only [cst, List.filter_append, List.map_append]; exact sumApp _ _

theorem cst_lets (k : Int) (i : Nat) (ws : List Nat) (c : Nat) : cst (lets k i ws) c = 0 := by
  have : (lets k i ws).filter (fun t => t.c == c && t.v.isNone) = [] := by
    rw [List.filter_eq_nil_iff]
    intro t ht
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
    simp
  unfold cst
  rw [this]; rfl

theorem fm_none {α β : Type} (g : α → Option β) : ∀ l : List α, (∀ a ∈ l, g a = none) → l.filterMap g = []
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, h a (List.mem_cons_self ..)]
    exact fm_none g l (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem vlets (i c : Nat) (g : Nat → Option Nat) (hg : ∀ a, g a = if a = c then some (var8 i a) else none) : ∀ ws : List Nat, ws.Nodup →
    ws.filterMap g = if ws.contains c = true then [var8 i c] else []
  | [], _ => rfl
  | a :: ws, hn => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
    rw [List.filterMap_cons, hg, vlets i c g hg ws h2]
    by_cases e : a = c
    · subst e
      simp [h1]
    · have : (c == a) = false := by simp; exact fun h => e h.symm
      simp only [e, ite_false, List.contains_cons, this, Bool.false_or]

theorem posV_lets (i c : Nat) (ws : List Nat) (hn : ws.Nodup) :
    posV (lets 1 i ws) c = if ws.contains c = true then [var8 i c] else [] := by
  unfold posV lets
  rw [List.filterMap_map]
  refine vlets i c _ (fun a => ?_) ws hn
  by_cases e : a = c <;> simp [e]
theorem negV_lets (i c : Nat) (ws : List Nat) (hn : ws.Nodup) :
    negV (lets (-1) i ws) c = if ws.contains c = true then [var8 i c] else [] := by
  unfold negV lets
  rw [List.filterMap_map]
  refine vlets i c _ (fun a => ?_) ws hn
  by_cases e : a = c <;> simp [e]
theorem posV_lets' (i c : Nat) (ws : List Nat) : posV (lets (-1) i ws) c = [] := by
  unfold posV lets
  rw [List.filterMap_map]
  exact fm_none _ _ (fun a _ => by simp)
theorem negV_lets' (i c : Nat) (ws : List Nat) : negV (lets 1 i ws) c = [] := by
  unfold negV lets
  rw [List.filterMap_map]
  exact fm_none _ _ (fun a _ => by simp)
theorem posV_none (k : Int) (h c : Nat) : posV [⟨k, none, h⟩] c = [] := by simp [posV]
theorem negV_none (k : Int) (h c : Nat) : negV [⟨k, none, h⟩] c = [] := by simp [negV]
theorem cst_none (k : Int) (h c : Nat) : cst [⟨k, none, h⟩] c = if h = c then k else 0 := by
  by_cases e : h = c <;> simp [cst, e]

theorem ifc (m c : Nat) (ws : List Nat) (hm : MB m ws) (hc : c < 5) {α : Type} (x y : α) :
    ifK (noB m (2 ^ c)) x y = if ws.contains c = true then y else x := by
  rw [hm.2 c hc]; cases ws.contains c <;> rfl

/-- positive rows -/
theorem pos_rows (W : List Word8) (c : Nat) (hc : c < 5) : ∀ ps : List (Nat × Nat), (∀ p ∈ ps, RR W p.1 p.2) →
    posV (posRows8 W (ps.map (·.1))) c = srcK (2 ^ c) c ps ∧ negV (posRows8 W (ps.map (·.1))) c = [] ∧
    cst (posRows8 W (ps.map (·.1))) c = -(inpK c ps : Int) ∧ (posRows8 W (ps.map (·.1))).all goodT = true ∧ inpK c ps ≤ ps.length
  | [], _ => ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  | (i, k) :: ps, h => by
    obtain ⟨l, x, ws, hi, e, hl, hx, hn, h5, hd, hm⟩ := h (i, k) (List.mem_cons_self ..)
    obtain ⟨a1, a2, a3, a4, a5⟩ := pos_rows W c hc ps (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have S : srcK (2 ^ c) c ((i, k) :: ps) = ifK (noB (Nat.mod k 32) (2 ^ c)) (srcK (2 ^ c) c ps) (var8 i c :: srcK (2 ^ c) c ps) := rfl
    have I : inpK c ((i, k) :: ps) = ifK (Nat.beq (Nat.mod (Nat.div k 32) 5) c) (Nat.succ (inpK c ps)) (inpK c ps) := rfl
    have hx5 : Nat.mod (Nat.div k 32) 5 = x := by
      dsimp only at hd
      rw [hd]; show (5 * l + x) % 5 = x; omega
    rw [hx5] at I
    dsimp only at e hm hi
    rw [show posRows8 W (((i, k) :: ps).map (·.1)) = rowForm8 (W.getD i dw8) ++ posRows8 W (ps.map (·.1)) from rfl, e, row_split]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [posV_app, posV_app, posV_lets i c ws hn, posV_none, a1, S, ifc _ c ws hm hc]
      cases ws.contains c <;> rfl
    · rw [negV_app, negV_app, negV_lets', negV_none, a2]; rfl
    · rw [cst_app, cst_app, cst_lets, cst_none, a3, I]
      by_cases q : x = c
      · subst q
        rw [show Nat.beq x x = true from Nat.beq_refl x]
        show _ = -((inpK x ps + 1 : Nat) : Int)
        simp; omega
      · have : Nat.beq x c = false := by cases hq : Nat.beq x c with
          | false => rfl
          | true => exact absurd (Nat.eq_of_beq_eq_true hq) q
        rw [this]
        show _ = -((inpK c ps : Nat) : Int)
        simp [q]
    · simp only [List.all_append, a4, Bool.and_true, Bool.and_eq_true]
      refine ⟨?_, by simp [goodT]; exact hx⟩
      rw [List.all_eq_true]
      intro t ht
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
      simp [goodT, h5 a ha]
    · rw [I]
      cases Nat.beq x c
      · exact Nat.le_succ_of_le a5
      · exact Nat.succ_le_succ a5

theorem beqI (x c : Nat) : ((b2n (Nat.beq x c) : Nat) : Int) = if x = c then 1 else 0 := by
  by_cases q : x = c
  · subst q; rw [show Nat.beq x x = true from Nat.beq_refl x]; simp [b2n, ifK]
  · have : Nat.beq x c = false := by cases hq : Nat.beq x c with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true hq) q
    rw [this]; simp [b2n, ifK, q]

def adjOK : Option (Nat × Nat) → Prop
  | none => True
  | some (t, u) => t < 5 ∧ u < 5

/-- the coordinates of a node -/
theorem node_form (W : List Word8) (ni n : Nat) (ps : List (Nat × Nat)) (adj : Option (Nat × Nat))
    (hn : RR W ni n) (hp : ∀ p ∈ ps, RR W p.1 p.2) (hl : ps.length ≤ 3) (ha : adjOK adj) :
    (nodeForm8 W (some ni) (ps.map (·.1)) adj).all goodT = true ∧
    ∀ c < 5, posV (nodeForm8 W (some ni) (ps.map (·.1)) adj) c = srcK (2 ^ c) c ps ∧
      negV (nodeForm8 W (some ni) (ps.map (·.1)) adj) c = ifK (noB (Nat.mod n 32) (2 ^ c)) [] [var8 ni c] ∧
      cst (nodeForm8 W (some ni) (ps.map (·.1)) adj) c = (cstK n ps adj c : Int) - 64 := by
  obtain ⟨l, x, ws, hi, e, hl', hx, hnd, h5, hd, hm⟩ := hn
  have hx5 : Nat.mod (Nat.div n 32) 5 = x := by rw [hd]; show (5 * l + x) % 5 = x; omega
  have N : negRow8 W (some ni) = lets (-1) ni ws ++ [⟨1, none, x⟩] := by
    show negF (rowForm8 (W.getD ni dw8)) = _
    rw [e, neg_split]
  unfold nodeForm8
  rw [N]
  refine ⟨?_, ?_⟩
  · obtain ⟨_, _, _, g, _⟩ := pos_rows W 0 (by decide) ps hp
    simp only [List.all_append, g, Bool.true_and, Bool.and_eq_true]
    refine ⟨⟨?_, by simp [goodT]; exact hx⟩, ?_⟩
    · rw [List.all_eq_true]
      intro t ht
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
      simp [goodT, h5 a ha]
    · cases adj with
      | none => rfl
      | some p => obtain ⟨t, u⟩ := p; simp [adjF, goodT]; exact ha
  · intro c hc
    obtain ⟨a1, a2, a3, _, a5⟩ := pos_rows W c hc ps hp
    have aP : posV (adjF adj) c = [] := by
      cases adj with
      | none => rfl
      | some p => simp [adjF, posV]
    have aN : negV (adjF adj) c = [] := by
      cases adj with
      | none => rfl
      | some p => simp [adjF, negV]
    refine ⟨?_, ?_, ?_⟩
    · simp only [posV_app, a1, posV_lets', posV_none, aP, List.append_nil]
    · simp only [negV_app, a2, negV_lets ni c ws hnd, negV_none, aN, List.append_nil, List.nil_append]
      rw [ifc _ c ws hm hc]
    · simp only [cst_app, a3, cst_lets, cst_none]
      have b := beqI x c
      cases adj with
      | none =>
        have : cstK n ps none c = 64 + b2n (Nat.beq x c) - inpK c ps := by rw [← hx5]; rfl
        rw [this, show cst (adjF none) c = 0 from rfl]
        omega
      | some p =>
        obtain ⟨t, u⟩ := p
        have : cstK n ps (some (t, u)) c = 64 + b2n (Nat.beq x c) + b2n (Nat.beq t c) - (inpK c ps + b2n (Nat.beq u c)) := by rw [← hx5]; rfl
        have A : cst (adjF (some (t, u))) c = (if t = c then 1 else 0) + (if u = c then -1 else 0) := by
          show cst ([⟨1, none, t⟩] ++ [⟨-1, none, u⟩]) c = _
          rw [cst_app, cst_none, cst_none]
        rw [this, A]
        have b1 := beqI t c
        have b3 := beqI u c
        have : (if u = c then (-1 : Int) else 0) = -(if u = c then 1 else 0) := by split <;> rfl
        have b4 : b2n (Nat.beq u c) ≤ 1 := by cases Nat.beq u c <;> decide
        rw [this]
        omega
end P20.Fast202

namespace P20.Fast202
open P20.Chk

/-! ### walks -/
def HasE (L : List Edge) (a b w : Nat) : Prop := ∃ e ∈ L, e.src = a ∧ e.dst = b ∧ (w : Int) ≤ e.w + 64

theorem best_ge (L : List Edge) (a b : Nat) (e : Edge) (he : e ∈ L) (h1 : e.src = a) (h2 : e.dst = b) :
    ∃ x, best L a b = some x ∧ e.w ≤ x := by
  have mono : ∀ (M : List Edge) (y : Int), ∃ x, M.foldl (fun m e => match m with | none => some e.w | some x => some (max x e.w)) (some y) = some x ∧ y ≤ x := by
    intro M
    induction M with
    | nil => intro y; exact ⟨y, rfl, Int.le_refl _⟩
    | cons f M ih =>
      intro y
      obtain ⟨x, hx, hy⟩ := ih (max y f.w)
      exact ⟨x, hx, Int.le_trans (Int.le_max_left _ _) hy⟩
  have key : ∀ (M : List Edge) (m : Option Int), e ∈ M → ∃ x, M.foldl (fun m e => match m with | none => some e.w | some x => some (max x e.w)) m = some x ∧ e.w ≤ x := by
    intro M
    induction M with
    | nil => intro m h; cases h
    | cons f M ih =>
      intro m h
      rcases List.mem_cons.mp h with rfl | h
      · cases m with
        | none => exact mono M e.w
        | some y =>
          obtain ⟨x, hx, hy⟩ := mono M (max y e.w)
          exact ⟨x, hx, Int.le_trans (Int.le_max_right _ _) hy⟩
      · exact ih _ h
  unfold best
  apply key
  rw [List.mem_filter]
  exact ⟨he, by simp [h1, h2]⟩

theorem pathK_sound (L : List Edge) (wt : Nat → Nat → Nat) (hw : ∀ a b, wt a b ≠ 0 → HasE L a b (wt a b)) (st : Nat) :
    ∀ (path : List Nat) (cur s t : Nat), pathK wt st path cur s t = true →
      ∃ w, pathW L cur path = some w ∧ lst cur path = st ∧ (t : Int) + 1 ≤ s + w
  | [], cur, s, t, h => by
    have h' : (Bool.rec (motive := fun _ => Bool) false (Nat.ble (Nat.succ t) s) (Nat.beq cur st) : Bool) = true := h
    rw [rand, Bool.and_eq_true] at h'
    have a := Nat.eq_of_beq_eq_true h'.1
    have b := Nat.le_of_ble_eq_true h'.2
    exact ⟨0, rfl, a, by omega⟩
  | b :: path, cur, s, t, h => by
    have h' : fN (wt cur b) (fun w => ifK (Nat.beq w 0) false
      (fN (Nat.add s w) fun s => fN (Nat.add t 64) fun t => pathK wt st path b s t)) = true := h
    simp only [fN_eq] at h'
    cases h0 : Nat.beq (wt cur b) 0 with
    | true => rw [h0] at h'; cases h'
    | false =>
      rw [h0] at h'
      obtain ⟨w, e1, e2, e3⟩ := pathK_sound L wt hw st path b _ _ h'
      obtain ⟨e, he, q1, q2, q3⟩ := hw cur b (fun q => by rw [q] at h0; cases h0)
      obtain ⟨x, hx, hxe⟩ := best_ge L cur b e he q1 q2
      refine ⟨x + w, ?_, e2, ?_⟩
      · simp only [pathW, hx, e1]
      · have : ((Nat.add s (wt cur b) : Nat) : Int) = s + wt cur b := rfl
        have : ((Nat.add t 64 : Nat) : Int) = t + 64 := rfl
        omega

theorem maxK_pos {a b : Nat} (P : Nat → Prop) (ha : a ≠ 0 → P a) (hb : b ≠ 0 → P b) : maxK a b ≠ 0 → P (maxK a b) := by
  rw [maxK_eq]
  intro h
  rcases Nat.le_total a b with q | q
  · rw [Nat.max_eq_right q] at h ⊢; exact hb h
  · rw [Nat.max_eq_left q] at h ⊢; exact ha h

def EnvOK (env : List KE) (cs : List (List Edge)) : Prop := ∀ k ∈ env, HasE (cs.getD k.c []) k.a k.b k.w

theorem HasE.mono {L M : List Edge} {a b w : Nat} (h : HasE L a b w) (s : ∀ e ∈ L, e ∈ M) : HasE M a b w := by
  obtain ⟨e, he, r⟩ := h; exact ⟨e, s e he, r⟩

theorem envW_sound (cs : List (List Edge)) (c a b : Nat) : ∀ env, EnvOK env cs → envW env c a b ≠ 0 → HasE (cs.getD c []) a b (envW env c a b)
  | [], _, h => absurd rfl h
  | k :: env, he, h => by
    have E : envW (k :: env) c a b = ifK (Nat.beq k.b b && (Nat.beq k.a a && Nat.beq k.c c)) (maxK k.w (envW env c a b)) (envW env c a b) := by
      show ifK (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Nat.beq k.c c) (Nat.beq k.a a)) (Nat.beq k.b b)) _ _ = _
      rw [rand, rand]; rfl
    have ih := envW_sound cs c a b env (fun x hx => he x (List.mem_cons_of_mem _ hx))
    rw [E] at h ⊢
    cases q : (Nat.beq k.b b && (Nat.beq k.a a && Nat.beq k.c c)) with
    | false => rw [q] at h; exact ih h
    | true =>
      rw [q] at h
      simp only [Bool.and_eq_true] at q
      have q1 := Nat.eq_of_beq_eq_true q.1
      have q2 := Nat.eq_of_beq_eq_true q.2.1
      have q3 := Nat.eq_of_beq_eq_true q.2.2
      refine maxK_pos (HasE (cs.getD c []) a b) (fun _ => ?_) ih h
      have := he k (List.mem_cons_self ..)
      rw [q1, q2, q3] at this
      exact this

/-! ### edges of a node -/
theorem nodeE_spec (W : List Word8) (ni n : Nat) (ps : List (Nat × Nat)) (adj : Option (Nat × Nat)) (f : List Term) (c : Nat)
    (h1 : posV f c = srcK (2 ^ c) c ps) (h2 : negV f c = ifK (noB (Nat.mod n 32) (2 ^ c)) [] [var8 ni c])
    (h3 : cst f c = (cstK n ps adj c : Int) - 64) :
    ∃ (S : List Nat) (d wt : Nat), (∀ {β : Type} (k : List Nat → Nat → Nat → β), nodeE ni n ps adj c (2 ^ c) k = k S d wt) ∧
      edgesOf f c = S.map fun s => ⟨s, d, (wt : Int) - 64⟩ := by
  have D : hd (negV f c) = ifK (noB (Nat.mod n 32) (2 ^ c)) 0 (var8 ni c) := by
    rw [h2]; cases noB (Nat.mod n 32) (2 ^ c) <;> rfl
  unfold edgesOf nodeE
  rw [D, h1, h3]
  simp only [fL_eq, fN_eq]
  cases srcK (2 ^ c) c ps with
  | nil =>
    refine ⟨[0], _, Nat.succ (cstK n ps adj c), fun k => rfl, ?_⟩
    simp only [List.length_nil, ite_true, List.map_cons, List.map_nil]
    congr 2
    show (cstK n ps adj c : Int) - 64 + 1 = ((cstK n ps adj c + 1 : Nat) : Int) - 64
    omega
  | cons s S =>
    refine ⟨s :: S, _, Nat.add (cstK n ps adj c) (lenK (s :: S)), fun k => rfl, ?_⟩
    rw [lenK_eq]
    have : ¬ (s :: S).length = 0 := by simp
    simp only [this, ite_false]
    apply List.map_congr_left
    intro u _
    congr 1
    show (cstK n ps adj c : Int) - 64 + ((s :: S).length : Int) = ((cstK n ps adj c + (s :: S).length : Nat) : Int) - 64
    omega

theorem memN_mem (a : Nat) : ∀ S, memN a S = true → a ∈ S
  | [], h => by cases h
  | s :: S, h => by
    have h' : (Bool.rec (motive := fun _ => Bool) (memN a S) true (Nat.beq a s) : Bool) = true := h
    rw [ror, Bool.or_eq_true] at h'
    rcases h' with h | h
    · rw [Nat.eq_of_beq_eq_true h]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (memN_mem a S h)

theorem nodeW (f : List Term) (c d wt : Nat) (S : List Nat) (hE : edgesOf f c = S.map fun s => ⟨s, d, (wt : Int) - 64⟩) (a b : Nat)
    (h : ifK (Nat.beq b d && memN a S) wt 0 ≠ 0) : HasE (edgesOf f c) a b (ifK (Nat.beq b d && memN a S) wt 0) := by
  cases q : (Nat.beq b d && memN a S) with
  | false => rw [q] at h; exact absurd rfl h
  | true =>
    simp only [Bool.and_eq_true] at q
    rw [hE]
    refine ⟨⟨a, d, (wt : Int) - 64⟩, List.mem_map.mpr ⟨a, memN_mem a S q.2, rfl⟩, rfl, (Nat.eq_of_beq_eq_true q.1).symm, ?_⟩
    show (wt : Int) ≤ (wt : Int) - 64 + 64
    omega

theorem seenK : ∀ c < 5, ∀ d < 5, ∀ s < 32, noB (Nat.lor (2 ^ d) s) (2 ^ c) = (!(Nat.beq c d) && noB s (2 ^ c)) := by decide +kernel
theorem shl2 : ∀ c < 5, Nat.shiftLeft 1 c = 2 ^ c ∧ 2 ^ c < 32 := by decide +kernel
theorem no31 : ∀ c < 5, noB 31 (2 ^ c) = false := by decide +kernel

theorem cycsK_sound (W : List Word8) (R F : List Nat) (B0 B1 B2 p0 p1 : Nat) (env : List KE) (cs : List (List Edge)) (he : EnvOK env cs)
    (hi : ∀ c < 5, ∀ a b, iniW R F B0 B1 B2 p0 p1 c (2 ^ c) a b ≠ 0 → HasE (cs.getD c []) a b (iniW R F B0 B1 B2 p0 p1 c (2 ^ c) a b))
    (ni n : Nat) (ps : List (Nat × Nat)) (adj : Option (Nat × Nat)) (f : List Term)
    (hf : ∀ c < 5, posV f c = srcK (2 ^ c) c ps ∧ negV f c = ifK (noB (Nat.mod n 32) (2 ^ c)) [] [var8 ni c] ∧
      cst f c = (cstK n ps adj c : Int) - 64) :
    ∀ (cyc : List (Nat × List Nat)) (seen : Nat), seen < 32 → cycsK R F B0 B1 B2 p0 p1 env ni n ps adj cyc seen = true →
      ∀ c < 5, noB seen (2 ^ c) = true → cyc.any (fun x => x.1 == c && cycOK (cs.getD c [] ++ edgesOf f c) x.2) = true
  | [], seen, _, h, c, hc, hs => by
    have : seen = 31 := Nat.eq_of_beq_eq_true h
    rw [this, no31 c hc] at hs; cases hs
  | (d, path) :: cyc, seen, hs32, h, c, hc, hs => by
    have h' : fN (Nat.shiftLeft 1 d) (fun C =>
      Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (fN (Nat.lor C seen) (cycsK R F B0 B1 B2 p0 p1 env ni n ps adj cyc))
       (nodeE ni n ps adj d C fun S d' W =>
        List.rec (motive := fun _ => Bool) false (fun st r _ =>
          pathK (fun a b => maxK (ifK (Bool.rec (motive := fun _ => Bool) false (memN a S) (Nat.beq b d')) W 0) (maxK (envW env d a b) (iniW R F B0 B1 B2 p0 p1 d C a b)))
            st r st 0 0) path)) (Nat.ble d 4)) = true := h
    rw [fN_eq, rand, rand, fN_eq] at h'
    simp only [Bool.and_eq_true] at h'
    obtain ⟨hd, hn, hr⟩ := h'
    have hd5 : d < 5 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true hd)
    obtain ⟨sh, s32⟩ := shl2 d hd5
    rw [sh] at hn hr
    rw [List.any_cons, Bool.or_eq_true]
    by_cases q : d = c
    · left
      subst q
      obtain ⟨g1, g2, g3⟩ := hf d hd5
      obtain ⟨S, d', wt, k1, k2⟩ := nodeE_spec W ni n ps adj f d g1 g2 g3
      rw [k1] at hn
      cases path with
      | nil => cases hn
      | cons st r =>
        dsimp only at hn
        obtain ⟨w, w1, w2, w3⟩ := pathK_sound (cs.getD d [] ++ edgesOf f d) _ (fun a b => by
          rw [rand]
          refine maxK_pos (HasE _ a b) (fun z => (nodeW f d d' wt S k2 a b z).mono (fun e m => List.mem_append.mpr (.inr m))) ?_
          refine maxK_pos (HasE _ a b) (fun z => (envW_sound cs d a b env he z).mono (fun e m => List.mem_append.mpr (.inl m))) ?_
          exact fun z => (hi d hd5 a b z).mono (fun e m => List.mem_append.mpr (.inl m))) st r st 0 0 hn
        simp only [cycOK, w1, w2, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
        omega
    · right
      refine cycsK_sound W R F B0 B1 B2 p0 p1 env cs he hi ni n ps adj f hf cyc _ (lor_lt s32 hs32) hr c hc ?_
      rw [seenK c hc d hd5 seen hs32, hs]
      cases hq : Nat.beq c d with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true hq).symm q
end P20.Fast202

namespace P20.Fast202
open P20.Chk

theorem no0 (x : Nat) : noB 0 x = true := by
  unfold noB
  rw [show Nat.land 0 x = 0 from Nat.zero_and x]; rfl

/-- what a table digit says about the formal value -/
def digOK (v : Nat) (x : V3) : Bool :=
  Nat.beq v 0 || (Nat.beq v 5 && decide (x = ⟨1, 0, 0⟩)) || (Nat.ble 1 v && Nat.ble v 4 && decide (x = lay (Nat.pred v)))

theorem dig2 : ∀ n < 4, ∀ p < 4, ∀ q < 4,
    digOK (Nat.mod (Nat.div tab2 (Nat.pow 8 (Nat.add n (Nat.add (Nat.mul 4 p) (Nat.mul 16 q))))) 8)
      (((lay p).add ((lay q).add V3.zero)).sub (lay n)) = true := by decide +kernel
theorem dig3 : ∀ n < 4, ∀ p < 4, ∀ q < 4, ∀ r < 4,
    digOK (Nat.mod (Nat.div tab3 (Nat.pow 8 (Nat.add n (Nat.add (Nat.mul 4 p) (Nat.add (Nat.mul 16 q) (Nat.mul 64 r)))))) 8)
      (((lay p).add ((lay q).add ((lay r).add V3.zero))).sub (lay n)) = true := by decide +kernel

def ForbOK (F : List Nat) (forb : List (V3 × Nat × Nat)) : Prop :=
  ∀ l < 4, ∀ t < 5, ∀ u < 5, noB (nth F (Nat.add (Nat.mul 5 l) t)) (2 ^ u) = true → (lay l, t, u) ∈ forb

/-- the final test on a digit -/
def digT (F : List Nat) (adj : Option (Nat × Nat)) (v : Nat) : Bool :=
  match adj with
  | none => !(Nat.beq v 0)
  | some (t, u) => Nat.ble t 4 && (Nat.ble u 4 && (Nat.ble 1 v && (Nat.ble v 4 &&
        noB (nth F (Nat.add (Nat.mul 5 (Nat.pred v)) t)) (Nat.shiftLeft 1 u))))

theorem digT_sound (F : List Nat) (forb : List (V3 × Nat × Nat)) (hF : ForbOK F forb) (adj : Option (Nat × Nat)) (v : Nat) (x : V3)
    (h1 : digOK v x = true) (h2 : digT F adj v = true) :
    adjOK adj ∧ (match adj with | none => T89.contains x | some (t, u) => forb.contains (x, t, u)) = true := by
  have T : ∀ l < 4, T89.contains (lay l) = true := by decide
  unfold digOK at h1
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
  cases adj with
  | none =>
    refine ⟨trivial, ?_⟩
    dsimp only [digT] at h2 ⊢
    rcases h1 with (h1 | h1) | h1
    · rw [h1] at h2; cases h2
    · rw [h1.2]; decide
    · rw [h1.2]
      have := Nat.le_of_ble_eq_true h1.1.2
      have := Nat.le_of_ble_eq_true h1.1.1
      exact T _ (by show v - 1 < 4; omega)
  | some p =>
    obtain ⟨t, u⟩ := p
    dsimp only [digT] at h2 ⊢
    simp only [Bool.and_eq_true] at h2
    obtain ⟨ht, hu, v1, v4, hb⟩ := h2
    have ht' : t < 5 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true ht)
    have hu' : u < 5 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true hu)
    have l1 := Nat.le_of_ble_eq_true v1
    have l4 := Nat.le_of_ble_eq_true v4
    refine ⟨⟨ht', hu'⟩, ?_⟩
    rcases h1 with (h1 | h1) | h1
    · have := Nat.eq_of_beq_eq_true h1; omega
    · have := Nat.eq_of_beq_eq_true h1.1; omega
    · rw [h1.2]
      rw [(shl2 u hu').1] at hb
      exact List.contains_iff_mem.mpr (hF _ (by show v - 1 < 4; omega) t ht' u hu' hb)

theorem RR.lay {W : List Word8} {i k : Nat} (h : RR W i k) : i < W.length ∧ Nat.div k 160 < 4 ∧ (W.getD i dw8).vec = Chk.lay (Nat.div k 160) := by
  obtain ⟨l, h, ws, hi, e, hl, hh, _, _, hd, _⟩ := h
  have : Nat.div k 160 = l := by
    have : k / 160 = k / 32 / 5 := by rw [Nat.div_div_eq_div_mul]
    show k / 160 = l
    rw [this]
    have hd' : k / 32 = 5 * l + h := hd
    rw [hd']; omega
  rw [this, e]
  exact ⟨hi, hl, rfl⟩

theorem baseK_sound (W : List Word8) (F : List Nat) (forb : List (V3 × Nat × Nat)) (hF : ForbOK F forb) (ni n : Nat)
    (ps : List (Nat × Nat)) (adj : Option (Nat × Nat)) (hn : RR W ni n) (hp : ∀ p ∈ ps, RR W p.1 p.2) (h : baseK F n ps adj = true) :
    baseOK8 W T89 forb (some ni) (ps.map (·.1)) adj = true ∧ ps.length ≤ 3 ∧ adjOK adj := by
  obtain ⟨i0, n4, vn⟩ := hn.lay
  have C : ∀ v0, (fN (Nat.mod v0 8) fun v => Option.rec (motive := fun _ => Bool) (notK (Nat.beq v 0))
    (fun p => Prod.rec (motive := fun _ => Bool) (fun t u =>
      (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
        (noB (nth F (Nat.add (Nat.mul 5 (Nat.pred v)) t)) (Nat.shiftLeft 1 u)) (Nat.ble v 4)) (Nat.ble 1 v)) (Nat.ble u 4)) (Nat.ble t 4) : Bool)) p) adj) = digT F adj (Nat.mod v0 8) := by
    intro v0
    rw [fN_eq]
    cases adj with
    | none => exact notK_eq _
    | some p => obtain ⟨t, u⟩ := p; dsimp only [digT]; simp only [rand]
  have Z : digOK 0 V3.zero = true := by decide
  match ps, hp with
  | [], _ =>
    exfalso
    have h' : digT F adj (Nat.mod 0 8) = true := by rw [← C 0]; exact (congrArg (· = true) (fN_eq (Nat.div n 160) _)).mp h
    cases adj with
    | none => cases h'
    | some p => obtain ⟨t, u⟩ := p; simp only [digT, Bool.and_eq_true] at h'; exact absurd h'.2.2.1 (by decide)
  | [p], _ =>
    exfalso
    have h' : digT F adj (Nat.mod 0 8) = true := by rw [← C 0]; exact (congrArg (· = true) (fN_eq (Nat.div n 160) _)).mp h
    cases adj with
    | none => cases h'
    | some p => obtain ⟨t, u⟩ := p; simp only [digT, Bool.and_eq_true] at h'; exact absurd h'.2.2.1 (by decide)
  | [p, q], hp =>
    obtain ⟨ip, p4, vp⟩ := (hp p (by simp)).lay
    obtain ⟨iq, q4, vq⟩ := (hp q (by simp)).lay
    have h' : digT F adj (Nat.mod (Nat.div tab2 (Nat.pow 8 (Nat.add (Nat.div n 160) (Nat.add (Nat.mul 4 (Nat.div p.2 160)) (Nat.mul 16 (Nat.div q.2 160)))))) 8) = true := by
      rw [← C]
      unfold baseK at h
      rw [fN_eq, fN_eq] at h
      exact h
    obtain ⟨a, b⟩ := digT_sound F forb hF adj _ _ (dig2 _ n4 _ p4 _ q4) h'
    refine ⟨?_, by simp, a⟩
    unfold baseOK8 idxOK8 nodeVec
    simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, ip, iq, i0, decide_true, Bool.true_and, posVec, negVec, vp, vq, vn]
    cases adj with
    | none => exact b
    | some z => exact b
  | [p, q, r], hp =>
    obtain ⟨ip, p4, vp⟩ := (hp p (by simp)).lay
    obtain ⟨iq, q4, vq⟩ := (hp q (by simp)).lay
    obtain ⟨ir, r4, vr⟩ := (hp r (by simp)).lay
    have h' : digT F adj (Nat.mod (Nat.div tab3 (Nat.pow 8 (Nat.add (Nat.div n 160) (Nat.add (Nat.mul 4 (Nat.div p.2 160)) (Nat.add (Nat.mul 16 (Nat.div q.2 160)) (Nat.mul 64 (Nat.div r.2 160))))))) 8) = true := by
      rw [← C]
      unfold baseK at h
      rw [fN_eq, fN_eq] at h
      exact h
    obtain ⟨a, b⟩ := digT_sound F forb hF adj _ _ (dig3 _ n4 _ p4 _ q4 _ r4) h'
    refine ⟨?_, by simp, a⟩
    unfold baseOK8 idxOK8 nodeVec
    simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, ip, iq, ir, i0, decide_true, Bool.true_and, posVec, negVec, vp, vq, vr, vn]
    cases adj with
    | none => exact b
    | some z => exact b
  | p :: q :: r :: s :: t, _ =>
    exfalso
    have h' : digT F adj (Nat.mod 0 8) = true := by rw [← C 0]; exact (congrArg (· = true) (fN_eq (Nat.div n 160) _)).mp h
    cases adj with
    | none => cases h'
    | some p => obtain ⟨t, u⟩ := p; simp only [digT, Bool.and_eq_true] at h'; exact absurd h'.2.2.1 (by decide)

theorem getR_sound (R : List Nat) : ∀ (is : List Nat) (k : List (Nat × Nat) → Bool), getR R is false k = true →
    ∃ ps : List (Nat × Nat), ps.map (·.1) = is ∧ (∀ p ∈ ps, getK R p.1 = some p.2) ∧ k ps = true
  | [], k, h => ⟨[], rfl, fun _ h => (by cases h), h⟩
  | i :: is, k, h => by
    have h' : Option.rec (motive := fun _ => Bool) false (fun n => fN n fun n => getR R is false fun t => k ((i, n) :: t)) (getK R i) = true := h
    cases hg : getK R i with
    | none => rw [hg] at h'; cases h'
    | some n =>
      rw [hg] at h'
      dsimp only at h'
      rw [fN_eq] at h'
      obtain ⟨ps, h1, h2, h3⟩ := getR_sound R is _ h'
      refine ⟨(i, n) :: ps, by rw [List.map_cons, h1], fun p hp => ?_, h3⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hg
      · exact h2 p hp

theorem getD_addAt (cs : List (List Edge)) (hl : cs.length = 5) (k : Nat) (hk : k < 5) (es : List Edge) (c : Nat) :
    (addAt cs k es).length = 5 ∧ (∀ e ∈ cs.getD c [], e ∈ (addAt cs k es).getD c []) ∧ ∀ e ∈ es, e ∈ (addAt cs k es).getD k [] := by
  unfold addAt
  refine ⟨by rw [List.length_set, hl], ?_, ?_⟩
  · intro e he
    by_cases q : k = c
    · subst q
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega : k < cs.length)] at he ⊢
      exact List.mem_append.mpr (.inl he)
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne q] at he ⊢
      exact he
  · intro e he
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega : k < cs.length)]
    exact List.mem_append.mpr (.inr he)

theorem mkTree_two (s s' : Step) (r : List Step) : mkTree (s :: s' :: r) = .node (some s.neg) s.pos s.adj [(s.kid, mkTree (s' :: r))] s.cyc := rfl

theorem srcK_pos (C c : Nat) : ∀ ps, ∀ u ∈ srcK C c ps, u ≠ 0
  | [], _, h => by cases h
  | (i, k) :: ps, u, h => by
    have S : srcK C c ((i, k) :: ps) = ifK (noB (Nat.mod k 32) C) (srcK C c ps) (var8 i c :: srcK C c ps) := rfl
    rw [S] at h
    cases q : noB (Nat.mod k 32) C with
    | true => rw [q] at h; exact srcK_pos C c ps u h
    | false =>
      rw [q] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.succ_ne_zero _
      · exact srcK_pos C c ps u h

theorem envOK_ext {env : List KE} {cs cs' : List (List Edge)} (h : EnvOK env cs) (m : ∀ c, ∀ e ∈ cs.getD c [], e ∈ cs'.getD c []) : EnvOK env cs' :=
  fun k hk => (h k hk).mono (m k.c)

theorem chainK_sound (W : List Word8) (forb : List (V3 × Nat × Nat)) (R F : List Nat) (B0 B1 B2 p0 p1 : Nat)
    (hR : ∀ i k, getK R i = some k → RR W i k) (hF : ForbOK F forb) :
    ∀ (ch : List Step) (env : List KE) (cs : List (List Edge)), cs.length = 5 → EnvOK env cs →
      (∀ c < 5, ∀ a b, iniW R F B0 B1 B2 p0 p1 c (2 ^ c) a b ≠ 0 → HasE (cs.getD c []) a b (iniW R F B0 B1 B2 p0 p1 c (2 ^ c) a b)) →
      chainK R F B0 B1 B2 p0 p1 ch env = true → checkA W T89 forb cs (mkTree ch) = true
  | [], _, _, _, _, _, h => by cases h
  | ⟨ni, pos, adj, kid, cyc⟩ :: rest, env, cs, hl, he, hi, h => by
    have h' : (getR R [ni] false fun ns => getR R pos false fun ps =>
      List.rec (motive := fun _ => Bool) false (fun n _ _ => Prod.rec (motive := fun _ => Bool) (fun _ n =>
        Bool.rec (motive := fun _ => Bool) false (List.rec (motive := fun _ => Bool) (cycsK R F B0 B1 B2 p0 p1 env ni n ps adj cyc 0) (fun _ _ _ =>
          Bool.rec (motive := fun _ => Bool) false (fN (Nat.shiftLeft 1 kid) fun K => Bool.rec (motive := fun _ => Bool) false
          (nodeE ni n ps adj kid K fun S d W =>
            chainK R F B0 B1 B2 p0 p1 rest (List.rec (motive := fun _ => List KE) env (fun s _ ih => ⟨kid, s, d, W⟩ :: ih) S))
           (cycsK R F B0 B1 B2 p0 p1 env ni n ps adj cyc K)) (Nat.ble kid 4)) rest) (baseK F n ps adj)) n) ns) = true := h
    obtain ⟨ns, n1, n2, h1⟩ := getR_sound R [ni] _ h'
    obtain ⟨ps, m1, m2, h2⟩ := getR_sound R pos _ h1
    match ns, n1 with
    | [(i', n)], n1 =>
      have : i' = ni := (List.cons.inj n1).1
      subst this
      dsimp only at h2
      rw [rand, Bool.and_eq_true] at h2
      obtain ⟨hb, h3⟩ := h2
      have hn := hR i' n (n2 (i', n) (by simp))
      have hp : ∀ p ∈ ps, RR W p.1 p.2 := fun p hp => hR _ _ (m2 p hp)
      obtain ⟨b1, b2, b3⟩ := baseK_sound W F forb hF i' n ps adj hn hp hb
      obtain ⟨g, N⟩ := node_form W i' n ps adj hn hp b2 b3
      subst m1
      have CV : ∀ kids c, c < 5 → (kids.any (·.1 == c) || cyc.any (fun x => x.1 == c && cycOK (cs.getD c [] ++ edgesOf (nodeForm8 W (some i') (ps.map (·.1)) adj) c) x.2)) = true →
          coversA cs (nodeForm8 W (some i') (ps.map (·.1)) adj) kids cyc c = true := by
        intro kids c hc hk
        obtain ⟨N1, N2, N3⟩ := N c hc
        unfold coversA
        rw [hk, Bool.and_true, Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · rw [N2]; cases noB (Nat.mod n 32) (2 ^ c) <;> rfl
        · rw [N1, List.all_eq_true]
          intro u hu
          simpa using srcK_pos _ _ _ u hu
      have five : ∀ (g : Nat → Bool), (∀ c, c < 5 → g c = true) → [0, 1, 2, 3, 4].all g = true := by
        intro g hg
        simp [hg 0, hg 1, hg 2, hg 3, hg 4]
      cases rest with
      | nil =>
        dsimp only at h3
        show checkA W T89 forb cs (.node (some i') (ps.map (·.1)) adj [] cyc) = true
        rw [checkA, b1, g, checkLA, Bool.true_and, Bool.true_and, Bool.and_true]
        apply five
        intro c hc
        apply CV _ c hc
        rw [cycsK_sound W R F B0 B1 B2 p0 p1 env cs he hi i' n ps adj _ N cyc 0 (by decide) h3 c hc (no0 _), Bool.or_true]
      | cons s' r =>
        dsimp only at h3
        rw [rand, Bool.and_eq_true] at h3
        obtain ⟨hk, h4⟩ := h3
        have hk5 : kid < 5 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true hk)
        obtain ⟨sh, s32⟩ := shl2 kid hk5
        rw [fN_eq, rand, Bool.and_eq_true, sh] at h4
        obtain ⟨hc', h5⟩ := h4
        obtain ⟨N1, N2, N3⟩ := N kid hk5
        obtain ⟨S, d, wt, k1, k2⟩ := nodeE_spec W i' n ps adj _ kid N1 N2 N3
        rw [k1] at h5
        rw [mkTree_two]
        dsimp only
        rw [checkA, b1, g, checkLA, checkLA, Bool.true_and, Bool.true_and, Bool.and_true, Bool.and_eq_true]
        refine ⟨five _ ?_, ?_⟩
        · intro c hc
          apply CV _ c hc
          by_cases q : kid = c
          · simp [q]
          · rw [cycsK_sound W R F B0 B1 B2 p0 p1 env cs he hi i' n ps adj _ N cyc _ s32 hc' c hc ?_, Bool.or_true]
            have := seenK c hc kid hk5 0 (by decide)
            rw [show Nat.lor (2 ^ kid) 0 = 2 ^ kid from lor0 _] at this
            rw [this]
            have z : noB 0 (2 ^ c) = true := no0 _
            rw [z, Bool.and_true]
            cases hq : Nat.beq c kid with
            | false => rfl
            | true => exact absurd (Nat.eq_of_beq_eq_true hq).symm q
        · have A := getD_addAt cs hl kid hk5 (edgesOf (nodeForm8 W (some i') (ps.map (·.1)) adj) kid)
          refine chainK_sound W forb R F B0 B1 B2 p0 p1 hR hF (s' :: r) _ _ (A 0).1 ?_ ?_ h5
          · have base := envOK_ext he (fun c => (A c).2.1)
            have G : ∀ T : List Nat, (∀ s ∈ T, s ∈ S) → EnvOK (List.rec (motive := fun _ => List KE) env (fun s _ ih => ⟨kid, s, d, wt⟩ :: ih) T)
                (addAt cs kid (edgesOf (nodeForm8 W (some i') (ps.map (·.1)) adj) kid)) := by
              intro T
              induction T with
              | nil => intro _; exact base
              | cons s T ih =>
                intro hT k hk
                rcases List.mem_cons.mp hk with rfl | hk
                · refine ⟨⟨s, d, (wt : Int) - 64⟩, (A 0).2.2 _ ?_, rfl, rfl, by show (wt : Int) ≤ (wt : Int) - 64 + 64; omega⟩
                  rw [k2]
                  exact List.mem_map.mpr ⟨s, hT s (List.mem_cons_self ..), rfl⟩
                · exact ih (fun x hx => hT x (List.mem_cons_of_mem _ hx)) k hk
            exact G S (fun _ h => h)
          · exact fun c hc a b z => (hi c hc a b z).mono (A c).2.1
end P20.Fast202

namespace P20.Fast202
open P20.Chk

/-! ### masks and words -/
def pop5 (m : Nat) : Nat := b2n (!noB m 1) + b2n (!noB m 2) + b2n (!noB m 4) + b2n (!noB m 8) + b2n (!noB m 16)
theorem fin_sub : ∀ m < 32, ∀ a < 5, ∀ c < 5, noB (subM m (2 ^ a)) (2 ^ c) = (noB m (2 ^ c) || Nat.beq c a) := by decide +kernel
theorem fin_pop : ∀ m < 32, ∀ a < 5, noB m (2 ^ a) = false → pop5 m = pop5 (subM m (2 ^ a)) + 1 := by decide +kernel
theorem fin_lor : ∀ m < 32, ∀ p < 5, ∀ c < 5, noB (Nat.lor m (2 ^ p)) (2 ^ c) = (noB m (2 ^ c) && !(Nat.beq c p)) := by decide +kernel
theorem fin_lor2 : ∀ m < 32, ∀ p < 32, ∀ c < 5, noB (Nat.lor m p) (2 ^ c) = (noB m (2 ^ c) && noB p (2 ^ c)) := by decide +kernel
theorem fin_one : ∀ m < 32, one m = Nat.beq (pop5 m) 1 ∧ one (low m) = Nat.beq (pop5 m) 2 := by decide +kernel

theorem beqN (c a : Nat) : Nat.beq c a = (c == a) := rfl

theorem pop_len : ∀ (ws : List Nat) (m : Nat), ws.Nodup → (∀ a ∈ ws, a < 5) → MB m ws → ws.length = pop5 m
  | [], m, _, _, h => by
    have e : ∀ c < 5, noB m (2 ^ c) = true := fun c hc => (h.2 c hc).trans rfl
    unfold pop5
    rw [show noB m 1 = true from e 0 (by decide), show noB m 2 = true from e 1 (by decide), show noB m 4 = true from e 2 (by decide),
      show noB m 8 = true from e 3 (by decide), show noB m 16 = true from e 4 (by decide)]
    rfl
  | a :: ws, m, hn, h5, h => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp hn
    have ha := h5 a (List.mem_cons_self ..)
    have hp := (shl2 a ha).2
    have h0 : noB m (2 ^ a) = false := by rw [h.2 a ha]; simp
    have ih := pop_len ws (subM m (2 ^ a)) n2 (fun x hx => h5 x (List.mem_cons_of_mem _ hx))
      ⟨subM_lt m h.1 _ hp, fun c hc => by
        rw [fin_sub m h.1 a ha c hc, h.2 c hc, beqN]
        by_cases q : c = a
        · subst q; simp [n1]
        · have : (c == a) = false := by simp [q]
          simp [this, q]⟩
    rw [fin_pop m h.1 a ha h0, ← ih]; rfl

theorem len12 {ws : List Nat} {m : Nat} (hn : ws.Nodup) (h5 : ∀ a ∈ ws, a < 5) (h : MB m ws) :
    (ws.length == 1) = one m ∧ (ws.length == 2) = one (low m) := by
  obtain ⟨a, b⟩ := fin_one m h.1
  rw [pop_len ws m hn h5 h, a, b]; exact ⟨rfl, rfl⟩

def bitsK (perm : List Nat) : List Nat := mapK (fun p => Nat.shiftLeft 1 p) perm

theorem bits_nth : ∀ (perm : List Nat), (∀ p ∈ perm, p < 5) → ∀ a, nth (bitsK perm) a ≠ 0 → nth (bitsK perm) a = 2 ^ (perm.getD a 0) ∧ perm.getD a 0 < 5
  | [], _, a, h => absurd rfl h
  | p :: perm, h5, 0, _ => by
    have hp := h5 p (List.mem_cons_self ..)
    exact ⟨(shl2 p hp).1, hp⟩
  | p :: perm, h5, a + 1, h => bits_nth perm (fun x hx => h5 x (List.mem_cons_of_mem _ hx)) a h

/-- `m` describes the letters of a word -/
def WR (m : Nat) (ws : List Nat) : Prop := ws.Nodup ∧ (∀ a ∈ ws, a < 5) ∧ MB m ws

theorem wordK_sound (perm : List Nat) (h5 : ∀ p ∈ perm, p < 5) : ∀ w : List Nat, wordK (bitsK perm) w ≤ 31 →
    WR (wordK (bitsK perm) w) (w.map (perm.getD · 0))
  | [], _ => ⟨List.nodup_nil, fun _ h => (by cases h), by show 0 < 32; decide, fun c _ => no0 _⟩
  | a :: w, h => by
    have E : wordK (bitsK perm) (a :: w) = if (Nat.beq (nth (bitsK perm) a) 0 || !(noB (wordK (bitsK perm) w) (nth (bitsK perm) a))) = true then 32
        else Nat.lor (wordK (bitsK perm) w) (nth (bitsK perm) a) := by
      show fN (wordK (bitsK perm) w) (fun m => fN (nth (bitsK perm) a) fun b =>
        ifK (Bool.rec (motive := fun _ => Bool) (notK (noB m b)) true (Nat.beq b 0)) 32 (Nat.lor m b)) = _
      rw [fN_eq, fN_eq, ifK_eq, ror, notK_eq]
    rw [E] at h ⊢
    cases q : (Nat.beq (nth (bitsK perm) a) 0 || !(noB (wordK (bitsK perm) w) (nth (bitsK perm) a))) with
    | true => rw [q] at h; exact absurd (show 32 ≤ 31 from h) (by decide)
    | false =>
      rw [q] at h
      simp only [Bool.false_eq_true, ite_false] at h ⊢
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at q
      obtain ⟨q1, q2⟩ := q
      obtain ⟨b1, b2⟩ := bits_nth perm h5 a (fun z => by rw [z] at q1; cases q1)
      have hw : wordK (bitsK perm) w ≤ 31 := Nat.le_trans Nat.left_le_or h
      obtain ⟨i1, i2, i3, i4⟩ := wordK_sound perm h5 w hw
      rw [b1] at q2 h ⊢
      rw [List.map_cons]
      refine ⟨List.nodup_cons.mpr ⟨?_, i1⟩, ?_, Nat.lt_succ_of_le h, ?_⟩
      · have := i4 _ b2
        rw [q2] at this
        simpa using this.symm
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact b2
        · exact i2 x hx
      · intro c hc
        rw [fin_lor _ (Nat.lt_succ_of_le hw) _ b2 c hc, i4 c hc, beqN, List.contains_cons, Bool.not_or, Bool.and_comm]

/-! ### rows -/
def CR (k : Nat) (x : Raw) : Prop := x.1 < 4 ∧ x.2.1 < 5 ∧ Nat.div k 32 = 5 * x.1 + x.2.1 ∧ WR (Nat.mod k 32) x.2.2

def RL : List Nat → List Raw → Prop
  | [], [] => True
  | k :: R, x :: X => CR k x ∧ RL R X
  | _, _ => False

theorem RL_app : ∀ {R : List Nat} {X : List Raw} {R' X'}, RL R X → RL R' X' → RL (R ++ R') (X ++ X')
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, ⟨a, b⟩, h => ⟨a, RL_app b h⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

theorem RL_get : ∀ {R : List Nat} {X : List Raw}, RL R X → ∀ i k, getK R i = some k → ∃ x, X[i]? = some x ∧ CR k x
  | [], [], _, i, k, h => by cases h
  | r :: R, x :: X, h, 0, k, e => by
    have : r = k := Option.some.inj e
    subst this
    exact ⟨x, rfl, h.1⟩
  | r :: R, x :: X, h, i + 1, k, e => RL_get h.2 i k e
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim

theorem mkW_get : ∀ (X : List Raw) (r i : Nat) (x : Raw), X[i]? = some x →
    i < (mkWFrom r X).length ∧ (mkWFrom r X).getD i dw8 = ⟨lay x.1, x.2.1, x.2.2.map fun a => (a, var8 (r + i) a)⟩
  | [], _, _, _, h => by simp at h
  | y :: X, r, 0, x, h => by
    simp at h; subst h
    exact ⟨Nat.succ_pos _, rfl⟩
  | y :: X, r, i + 1, x, h => by
    obtain ⟨a, b⟩ := mkW_get X (r + 1) i x (by simpa using h)
    refine ⟨Nat.succ_lt_succ a, ?_⟩
    rw [show r + (i + 1) = r + 1 + i by omega]
    exact b

theorem RL_RR {R : List Nat} {X : List Raw} (h : RL R X) (i k : Nat) (e : getK R i = some k) : RR (mkW8 X) i k := by
  obtain ⟨x, hx, c1, c2, c3, c4, c5, c6⟩ := RL_get h i k e
  obtain ⟨a, b⟩ := mkW_get X 0 i x hx
  rw [Nat.zero_add] at b
  exact ⟨x.1, x.2.1, x.2.2, a, b, c1, c2, c4, c5, c3, c6⟩

theorem mem_edgesFrom (fu : List (List Nat)) (bs : List (Nat × Nat × Nat)) : ∀ (X : List Raw) (r i : Nat) (x : Raw), X[i]? = some x →
    ∀ e ∈ rowEdges fu bs (r + i) x, e ∈ edgesFrom fu bs r X
  | [], _, _, _, h, _, _ => by simp at h
  | y :: X, r, 0, x, h, e, he => by
    simp at h; subst h
    exact List.mem_append.mpr (.inl he)
  | y :: X, r, i + 1, x, h, e, he => by
    refine List.mem_append.mpr (.inr (mem_edgesFrom fu bs X (r + 1) i x (by simpa using h) e ?_))
    rw [show r + 1 + i = r + (i + 1) by omega]
    exact he

/-- `F` lists the masks of the supports `fu` -/
def FL (F : List Nat) (fu : List (List Nat)) : Prop := ∀ i < 20, WR (nth F i) (fu.getD i [])

theorem forb_ok {F : List Nat} {fu : List (List Nat)} (h : FL F fu) : ForbOK F (forb89 fu) := by
  intro l hl t ht u hu hb
  have := (h (5 * l + t) (by omega)).2.2.2 u hu
  have hb' : noB (nth F (5 * l + t)) (2 ^ u) = true := hb
  rw [hb'] at this
  unfold forb89
  rw [List.mem_flatMap]
  refine ⟨l, by simp; omega, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨t, by simp; omega, ?_⟩
  rw [List.mem_map]
  refine ⟨u, ?_, rfl⟩
  rw [List.mem_filter]
  exact ⟨by simp; omega, this.symm⟩

theorem byAxis_get (es : List Edge) (c : Nat) (hc : c < 5) (e : Edge) (he : e ∈ es) (h : (e.dst + 4) % 5 = c) : e ∈ (byAxis es).getD c [] := by
  have : (byAxis es).getD c [] = es.filter fun e => (e.dst + 4) % 5 == c := by
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [this, List.mem_filter]
  exact ⟨he, by simp [h]⟩

theorem nth_some {R : List Nat} {i : Nat} {C : Nat} (h : noB (Nat.mod (nth R i) 32) C = false) : getK R i = some (nth R i) := by
  unfold nth at h ⊢
  cases q : getK R i with
  | none =>
    rw [q] at h
    exact absurd h (by rw [show noB (Nat.mod 0 32) C = true from no0 _]; decide)
  | some k => rfl

theorem var_of {a c : Nat} (h0 : Nat.beq a 0 = false) (h : Nat.beq (Nat.mod (Nat.pred a) 5) c = true) : a = var8 (Nat.div (Nat.pred a) 5) c := by
  have h1 : (a - 1) % 5 = c := Nat.eq_of_beq_eq_true h
  have h2 : a ≠ 0 := fun q => by rw [q] at h0; cases h0
  show a = 5 * ((a - 1) / 5) + c + 1
  omega

theorem init_ok {R F : List Nat} {X : List Raw} {fu : List (List Nat)} (hR : RL R X) (hF : FL F fu) (bs : List (Nat × Nat × Nat))
    (B0 B1 B2 p0 p1 : Nat) (hp : p0 < 5) (b0 : (1, B0, 0) ∈ bs) (b1 : (p1, B1, p0) ∈ bs) (b2 : (p1, B2, p0) ∈ bs) :
    ∀ c < 5, ∀ a b, iniW R F B0 B1 B2 p0 p1 c (2 ^ c) a b ≠ 0 →
      HasE ((byAxis (edgesFrom fu bs 0 X)).getD c []) a b (iniW R F B0 B1 B2 p0 p1 c (2 ^ c) a b) := by
  intro c hc a b
  have hv : ∀ r, (var8 r c + 4) % 5 = c := by intro r; unfold var8; omega
  unfold iniW
  simp only [fN_eq, rand, ror]
  cases ha : Nat.beq a 0 with
  | true =>
    have ha' := Nat.eq_of_beq_eq_true ha
    cases hb : Nat.beq b 0 with
    | true => exact fun h => absurd rfl h
    | false =>
      cases hm : Nat.beq (Nat.mod (Nat.pred b) 5) c with
      | false => exact fun h => absurd rfl h
      | true =>
        have e := var_of hb hm
        generalize Nat.div (Nat.pred b) 5 = r at *
        dsimp only [ifK]
        cases hn : noB (Nat.mod (nth R r) 32) (2 ^ c) with
        | true => exact fun h => absurd rfl h
        | false =>
          intro _
          obtain ⟨x, hx, c1, c2, c3, c4, c5, c6⟩ := RL_get hR r _ (nth_some hn)
          have hmem : c ∈ x.2.2 := by have := c6.2 c hc; rw [hn] at this; simpa using this.symm
          have L := (len12 c4 c5 c6).1
          refine ⟨⟨0, var8 r c, if x.2.2.length == 1 then 2 else 1⟩, byAxis_get _ c hc _ (mem_edgesFrom fu bs X 0 r x hx _ ?_) (hv r), ha'.symm, e.symm, ?_⟩
          · unfold rowEdges
            rw [List.mem_flatMap]
            exact ⟨c, hmem, by rw [Nat.zero_add]; exact List.mem_cons_self ..⟩
          · rw [L]
            cases one (Nat.mod (nth R r) 32) <;> exact Int.le_refl _
  | false =>
    cases hm : Nat.beq (Nat.mod (Nat.pred a) 5) c with
    | false => exact fun h => absurd rfl h
    | true =>
      have e := var_of ha hm
      generalize Nat.div (Nat.pred a) 5 = r at *
      dsimp only [ifK]
      cases hn : noB (Nat.mod (nth R r) 32) (2 ^ c) with
      | true => exact fun h => absurd rfl h
      | false =>
        obtain ⟨x, hx, c1, c2, c3, c4, c5, c6⟩ := RL_get hR r _ (nth_some hn)
        have hmem : c ∈ x.2.2 := by have := c6.2 c hc; rw [hn] at this; simpa using this.symm
        rw [c3]
        obtain ⟨f1, f2, f3⟩ := hF (5 * x.1 + x.2.1) (by omega)
        have L := (len12 f1 f2 f3).2
        cases ho : one (low (nth F (5 * x.1 + x.2.1))) with
        | false => exact fun h => absurd rfl h
        | true =>
          rw [ho] at L
          have G : ∀ B q, q < 5 → (c, B, q) ∈ bs → HasE ((byAxis (edgesFrom fu bs 0 X)).getD c []) a (var8 B c)
              (Bool.rec (motive := fun _ => Nat) 64 65 (noB (nth F (5 * x.1 + x.2.1)) (2 ^ q))) := by
            intro B q hq hB
            refine ⟨⟨var8 r c, var8 B c, if (fu.getD (5 * x.1 + x.2.1) []).contains q then 0 else 1⟩, byAxis_get _ c hc _ (mem_edgesFrom fu bs X 0 r x hx _ ?_) (hv B), e.symm, rfl, ?_⟩
            · unfold rowEdges
              rw [List.mem_flatMap]
              refine ⟨c, hmem, List.mem_cons_of_mem _ ?_⟩
              rw [List.mem_map]
              refine ⟨(c, B, q), ?_, by rw [Nat.zero_add]⟩
              rw [List.mem_filter]
              exact ⟨hB, by simp only [beq_self_eq_true, L, Bool.and_self]⟩
            · rw [f3.2 q hq]
              cases (fu.getD (5 * x.1 + x.2.1) []).contains q <;> exact Int.le_refl _
          cases h1 : (Nat.beq c 1 && Nat.beq b (Nat.succ (Nat.add (Nat.mul 5 B0) 1))) with
          | true =>
            simp only [Bool.and_eq_true] at h1
            have c1' := Nat.eq_of_beq_eq_true h1.1
            have b1' := Nat.eq_of_beq_eq_true h1.2
            subst c1'
            intro _
            rw [b1']
            exact G B0 0 (by decide) b0
          | false =>
            cases h2 : (Nat.beq c p1 && (Nat.beq b (Nat.succ (Nat.add (Nat.mul 5 B1) c)) || Nat.beq b (Nat.succ (Nat.add (Nat.mul 5 B2) c)))) with
            | false => exact fun h => absurd rfl h
            | true =>
              simp only [Bool.and_eq_true, Bool.or_eq_true] at h2
              have c1' := Nat.eq_of_beq_eq_true h2.1
              subst c1'
              intro _
              rw [(shl2 p0 hp).1]
              rcases h2.2 with b' | b'
              · rw [Nat.eq_of_beq_eq_true b']; exact G B1 p0 hp b1
              · rw [Nat.eq_of_beq_eq_true b']; exact G B2 p0 hp b2

/-- the chain checker against the original one -/
theorem core_sound {R F : List Nat} {X : List Raw} {fu : List (List Nat)} (hR : RL R X) (hF : FL F fu) (bs : List (Nat × Nat × Nat))
    (B0 B1 B2 p0 p1 : Nat) (hp : p0 < 5) (b0 : (1, B0, 0) ∈ bs) (b1 : (p1, B1, p0) ∈ bs) (b2 : (p1, B2, p0) ∈ bs)
    (ch : List Step) (h : chainK R F B0 B1 B2 p0 p1 ch [] = true) :
    checkA (mkW8 X) T89 (forb89 fu) (byAxis (edgesFrom fu bs 0 X)) (mkTree ch) = true :=
  chainK_sound _ _ R F B0 B1 B2 p0 p1 (RL_RR hR) (forb_ok hF) ch [] _ rfl (fun _ h => by cases h)
    (init_ok hR hF bs B0 B1 B2 p0 p1 hp b0 b1 b2) h
end P20.Fast202

namespace P20.Fast202
open P20.Chk

theorem idxK_eq : ∀ (perm : List Nat) (h : Nat), idxK perm h = idxOf perm h
  | [], _ => rfl
  | p :: perm, h => by
    show ifK (Nat.beq p h) 0 (Nat.succ (idxK perm h)) = List.idxOf h (p :: perm)
    rw [idxK_eq perm h, List.idxOf_cons, beqN]
    unfold idxOf
    cases (p == h) <;> rfl

theorem optD {α : Type} (sel : List (List α)) (n : Nat) :
    (Option.rec (motive := fun _ => List α) [] (fun v => v) (getK sel n) : List α) = sel.getD n [] := by
  rw [getK_eq]
  induction sel generalizing n with
  | nil => rfl
  | cons x xs ih => cases n with
    | zero => rfl
    | succ n => exact ih n

theorem nthD : ∀ (xs : List Nat) (n : Nat), nth xs n = xs.getD n 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => nthD xs n

/-- the renamed cell -/
def cel (perm : List Nat) (sel : List (List (List Nat))) (n : Nat) : List Nat := (sel.getD n []).map (wordK (bitsK perm))

theorem cellsK_eq (perm : List Nat) (sel : List (List (List Nat))) (off : Nat) :
    cellsK perm (bitsK perm) sel off = [cel perm sel (off + idxOf perm 0), cel perm sel (off + idxOf perm 1),
      cel perm sel (off + idxOf perm 2), cel perm sel (off + idxOf perm 3), cel perm sel (off + idxOf perm 4)] := by
  unfold cellsK cel
  simp only [mapK_eq, List.map_cons, List.map_nil, idxK_eq, optD]
  rfl

def ok31 (c : List Nat) : Prop := ∀ m ∈ c, m ≤ 31

theorem okCells_eq {cs : List (List Nat)} (h : okCells cs = true) : ∀ c ∈ cs, ok31 c := by
  unfold okCells at h
  simp only [allK_eq, List.all_eq_true] at h
  exact fun c hc m hm => Nat.le_of_ble_eq_true (h c hc m hm)

theorem cell_rows (perm : List Nat) (h5 : ∀ p ∈ perm, p < 5) (l h n : Nat) (hl : l < 4) (hh : h < 5) (hn : n = 5 * l + h) :
    ∀ cell : List (List Nat), ok31 (cell.map (wordK (bitsK perm))) →
      RL ((cell.map (wordK (bitsK perm))).map fun m => Nat.add (Nat.mul n 32) m) (cellRows l h cell (perm.getD · 0))
  | [], _ => trivial
  | w :: cell, H => by
    have hw := H _ (List.mem_cons_self ..)
    refine ⟨⟨hl, hh, ?_, ?_⟩, cell_rows perm h5 l h n hl hh hn cell (fun m hm => H m (List.mem_cons_of_mem _ hm))⟩
    · show (n * 32 + wordK (bitsK perm) w) / 32 = 5 * l + h; omega
    · rw [show Nat.mod (Nat.add (Nat.mul n 32) (wordK (bitsK perm) w)) 32 = wordK (bitsK perm) w by
        show (n * 32 + wordK (bitsK perm) w) % 32 = _; omega]
      exact wordK_sound perm h5 w hw

theorem rowsK_cons (c : List Nat) (cs : List (List Nat)) (n : Nat) :
    rowsK (c :: cs) n = c.map (fun m => Nat.add (Nat.mul n 32) m) ++ rowsK cs (Nat.succ n) := by
  show appK (mapK _ c) _ = _
  rw [appK_eq, mapK_eq]; rfl

def cells10 (perm : List Nat) (sel : List (List (List Nat))) : List (List Nat) :=
  appK (cellsK perm (bitsK perm) sel 0) (cellsK perm (bitsK perm) sel 5)

theorem colour_ok (perm : List Nat) (h5 : ∀ p ∈ perm, p < 5) (sel : List (List (List Nat))) (l0 n : Nat) (hl : l0 + 1 < 4) (hn : n = 5 * l0)
    (h : okCells (cells10 perm sel) = true) : RL (rowsK (cells10 perm sel) n) (colourRows sel perm l0) := by
  have H := okCells_eq h
  unfold cells10 at H ⊢
  rw [appK_eq, cellsK_eq, cellsK_eq] at H ⊢
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Nat.zero_add] at H ⊢
  obtain ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4⟩ := H
  simp only [rowsK_cons]
  rw [show ∀ m, rowsK [] m = [] from fun _ => rfl, List.append_nil]
  unfold colourRows
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  have g0 := cell_rows perm h5 l0 0 n (by omega) (by decide) (by omega) _ a0
  have g1 := cell_rows perm h5 l0 1 (n+1) (by omega) (by decide) (by omega) _ a1
  have g2 := cell_rows perm h5 l0 2 (n+1+1) (by omega) (by decide) (by omega) _ a2
  have g3 := cell_rows perm h5 l0 3 (n+1+1+1) (by omega) (by decide) (by omega) _ a3
  have g4 := cell_rows perm h5 l0 4 (n+1+1+1+1) (by omega) (by decide) (by omega) _ a4
  have e0 := cell_rows perm h5 (l0+1) 0 (n+1+1+1+1+1) hl (by decide) (by omega) _ b0
  have e1 := cell_rows perm h5 (l0+1) 1 (n+1+1+1+1+1+1) hl (by decide) (by omega) _ b1
  have e2 := cell_rows perm h5 (l0+1) 2 (n+1+1+1+1+1+1+1) hl (by decide) (by omega) _ b2
  have e3 := cell_rows perm h5 (l0+1) 3 (n+1+1+1+1+1+1+1+1) hl (by decide) (by omega) _ b3
  have e4 := cell_rows perm h5 (l0+1) 4 (n+1+1+1+1+1+1+1+1+1) hl (by decide) (by omega) _ b4
  exact RL_app g0 (RL_app g1 (RL_app g2 (RL_app g3 (RL_app g4 (RL_app e0 (RL_app e1 (RL_app e2 (RL_app e3 e4))))))))

/-! ### supports -/
theorem or_cell (perm : List Nat) (h5 : ∀ p ∈ perm, p < 5) : ∀ cell : List (List Nat), ok31 (cell.map (wordK (bitsK perm))) →
    MB (orL (cell.map (wordK (bitsK perm)))) (cell.flatten.map (perm.getD · 0)) ∧ ∀ a ∈ cell.flatten.map (perm.getD · 0), a < 5
  | [], _ => ⟨⟨by show 0 < 32; decide, fun c _ => no0 _⟩, fun _ h => by cases h⟩
  | w :: cell, H => by
    obtain ⟨w1, w2, w3, w4⟩ := wordK_sound perm h5 w (H _ (List.mem_cons_self ..))
    obtain ⟨⟨m1, m2⟩, m3⟩ := or_cell perm h5 cell (fun m hm => H m (List.mem_cons_of_mem _ hm))
    rw [List.flatten_cons, List.map_append]
    refine ⟨⟨lor_lt w3 m1, fun c hc => ?_⟩, fun a ha => ?_⟩
    · show noB (Nat.lor (wordK (bitsK perm) w) (orL (cell.map (wordK (bitsK perm))))) (2 ^ c) = _
      rw [fin_lor2 _ w3 _ m1 c hc, w4 c hc, m2 c hc, ← Bool.not_or]
      congr 1
      rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, List.contains_iff_mem, List.mem_append]
    · rcases List.mem_append.mp ha with h | h
      · exact w2 a h
      · exact m3 a h

theorem full_cell (perm : List Nat) (h5 : ∀ p ∈ perm, p < 5) (cell : List (List Nat)) (h : ok31 (cell.map (wordK (bitsK perm)))) :
    WR (orL (cell.map (wordK (bitsK perm)))) (dedupN (cell.flatten.map (perm.getD · 0))) := by
  obtain ⟨⟨a, b⟩, c⟩ := or_cell perm h5 cell h
  refine ⟨nodup_dedupN _, fun x hx => c x ((mem_dedupN _ x).mp hx), a, fun x hx => ?_⟩
  rw [b x hx]
  congr 1
  rw [Bool.eq_iff_iff]; simp only [List.contains_iff_mem, mem_dedupN]

def F10 (F : List Nat) (fu : List (List Nat)) : Prop := F.length = 10 ∧ fu.length = 10 ∧ ∀ i < 10, WR (F.getD i 0) (fu.getD i [])

theorem full_ok (perm : List Nat) (h5 : ∀ p ∈ perm, p < 5) (sel : List (List (List Nat)))
    (h : okCells (cells10 perm sel) = true) : F10 (mapK orL (cells10 perm sel)) (fullCells sel perm) := by
  have H := okCells_eq h
  unfold cells10 at H ⊢
  rw [appK_eq, cellsK_eq, cellsK_eq] at H ⊢
  rw [mapK_eq]
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at H ⊢
  obtain ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4⟩ := H
  refine ⟨rfl, rfl, fun i hi => ?_⟩
  match i, hi with
  | 0, _ => exact full_cell perm h5 _ a0
  | 1, _ => exact full_cell perm h5 _ a1
  | 2, _ => exact full_cell perm h5 _ a2
  | 3, _ => exact full_cell perm h5 _ a3
  | 4, _ => exact full_cell perm h5 _ a4
  | 5, _ => exact full_cell perm h5 _ b0
  | 6, _ => exact full_cell perm h5 _ b1
  | 7, _ => exact full_cell perm h5 _ b2
  | 8, _ => exact full_cell perm h5 _ b3
  | 9, _ => exact full_cell perm h5 _ b4

theorem FL_app {F1 F2 : List Nat} {u1 u2 : List (List Nat)} (h1 : F10 F1 u1) (h2 : F10 F2 u2) : FL (F1 ++ F2) (u1 ++ u2) := by
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨b1, b2, b3⟩ := h2
  intro i hi
  rw [nthD]
  simp only [List.getD_eq_getElem?_getD] at a3 b3 ⊢
  by_cases q : i < 10
  · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    exact a3 i q
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), a1, a2]
    exact b3 (i - 10) (by omega)

theorem findK_eq (l h cell : Nat) (hh : h < 5) (hc : cell = 5 * l + h) : ∀ {R : List Nat} {X : List Raw} (n : Nat), RL R X →
    findK cell R n = n + firstRow X l h
  | [], [], n, _ => rfl
  | k :: R, x :: X, n, ⟨⟨c1, c2, c3, _⟩, r⟩ => by
    have E : findK cell (k :: R) n = ifK (Nat.beq (Nat.div k 32) cell) n (findK cell R (Nat.succ n)) := rfl
    unfold firstRow
    rw [E, findK_eq l h cell hh hc (Nat.succ n) r, List.findIdx_cons]
    have : Nat.beq (Nat.div k 32) cell = (x.1 == l && x.2.1 == h) := by
      rw [Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beqN, beq_iff_eq, c3]
      constructor
      · intro q; omega
      · rintro ⟨q1, q2⟩; omega
    rw [this]
    unfold firstRow
    cases (x.1 == l && x.2.1 == h)
    · show Nat.succ n + _ = n + (_ + 1); omega
    · rfl
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

theorem permOK_sound {perm : List Nat} (h : permOK perm (bitsK perm) = true) :
    (∀ p ∈ perm, p < 5) ∧ (∀ h < 5, idxOf perm h < 5) ∧ perm.getD 0 0 < 5 := by
  unfold permOK at h
  simp only [rand, Bool.and_eq_true, allK_eq, List.all_eq_true, lenK_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have a : ∀ p ∈ perm, p < 5 := fun p hp => Nat.lt_succ_of_le (Nat.le_of_ble_eq_true (h2 p hp))
  have F : ∀ p0 < 5, ∀ p1 < 5, ∀ p2 < 5, ∀ p3 < 5, ∀ p4 < 5, (!(Nat.beq (orL (bitsK [p0, p1, p2, p3, p4])) 31) ||
      [0, 1, 2, 3, 4].all fun h => Nat.ble (idxOf [p0, p1, p2, p3, p4] h) 4) = true := by decide +kernel
  have n := Nat.eq_of_beq_eq_true h1
  match perm, n with
  | [p0, p1, p2, p3, p4], _ =>
    have f := F p0 (a _ (by simp)) p1 (a _ (by simp)) p2 (a _ (by simp)) p3 (a _ (by simp)) p4 (a _ (by simp))
    rw [h3, Bool.not_true, Bool.false_or, List.all_eq_true] at f
    exact ⟨a, fun h hh => Nat.lt_succ_of_le (Nat.le_of_ble_eq_true (f h (by simp; omega))), a _ (by simp)⟩

theorem idP5 : ∀ p ∈ idP, p < 5 := by decide

theorem entryK_sound {sel1 sel2 : List (List (List Nat))} {perm : List Nat} {ch : List Step} (o1 : okCells (cells10 idP sel1) = true)
    (h : entryK (rowsK (cells10 idP sel1) 0) (mapK orL (cells10 idP sel1)) sel2 perm ch = true) : pairOK sel1 sel2 perm ch = true := by
  unfold entryK at h
  simp only [fL_eq, fLL_eq, fN_eq, rand, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h1' : permOK perm (bitsK perm) = true := h1
  obtain ⟨p5, _, p0⟩ := permOK_sound h1'
  have h2' : okCells (cells10 perm sel2) = true := h2
  have r := RL_app (colour_ok idP idP5 sel1 0 0 (by decide) rfl o1) (colour_ok perm p5 sel2 2 10 (by decide) rfl h2')
  have f := FL_app (full_ok idP idP5 sel1 o1) (full_ok perm p5 sel2 h2')
  rw [appK_eq (rowsK _ _), appK_eq (mapK orL _)] at h3
  unfold pairOK pairCore initE
  have e0 := findK_eq 0 0 0 (by decide) rfl 0 r
  have e1 := findK_eq 2 (perm.getD 0 0) (Nat.add 10 (perm.getD 0 0)) p0 rfl 0 r
  rw [Nat.zero_add] at e0 e1
  refine core_sound r f (betas (rows89 sel1 sel2 perm) perm) (firstRow (rows89 sel1 sel2 perm) 0 0)
    (firstRow (rows89 sel1 sel2 perm) 2 (perm.getD 0 0)) (firstRow (rows89 sel1 sel2 perm) 2 (perm.getD 0 0)) (perm.getD 0 0) (perm.getD 1 0) p0 ?_ ?_ ?_ ch ?_
  · unfold betas; exact List.mem_cons_self ..
  · unfold betas; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · unfold betas; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · unfold rows89
    rw [← e0, ← e1]
    rw [nthD perm 0, nthD perm 1] at h3
    exact h3

theorem partK_sound {sel : List (List (List (List Nat)))} {u v : Nat} {data : List (List Nat × List Step)}
    (h : partK (sel.getD u []) (sel.getD v []) data = true) : partOK sel u v data = true := by
  unfold partK at h
  simp only [fL_eq, fLL_eq, rand, Bool.and_eq_true, allK_eq, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  unfold partOK
  rw [List.all_eq_true]
  exact fun c hc => entryK_sound h1 (h2 c hc)

/-! ### midpoint colours -/
theorem mSupp_eq : midTabs.map (·.map supp) = mSupp := by decide +kernel

theorem tab_cells (t r : Nat) (hr : r < 5) : (tabCells t).getD r [] = (if t < 6 then [(mSupp.getD t []).getD r []] else []) ∧
    (tabCells t).getD (5 + r) [] = (if t < 6 then [(mSupp.getD t []).getD r []] else []) := by
  by_cases q : t < 6
  · rw [ite_eq_left q]
    have : ∀ t < 6, ∀ r < 5, (tabCells t).getD r [] = [(mSupp.getD t []).getD r []] ∧ (tabCells t).getD (5 + r) [] = [(mSupp.getD t []).getD r []] := by
      decide +kernel
    exact this t q r hr
  · rw [ite_eq_right q]
    have : tabCells t = [] := by
      unfold tabCells
      have : midTabs.getD t [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by show 6 ≤ t; omega)]; rfl
      rw [this]; rfl
    rw [this]; exact ⟨rfl, rfl⟩

theorem maskD_get (pat : List (List (List Nat))) (keep : List Bool) (r : Nat) (hr : r < 5) :
    (maskD pat keep).getD r [] = (if keep.getD r false then pat.getD r [] else []) ∧
    (maskD pat keep).getD (5 + r) [] = (if keep.getD r false then pat.getD r [] else []) := by
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem optB (keep : List Bool) (n : Nat) : (Option.rec (motive := fun _ => Bool) false (fun v => v) (getK keep n) : Bool) = keep.getD n false := by
  rw [getK_eq]
  induction keep generalizing n with
  | nil => rfl
  | cons x xs ih => cases n with
    | zero => rfl
    | succ n => exact ih n

theorem cellsD_eq {perm : List Nat} (hi : ∀ h < 5, idxOf perm h < 5) (pat : List (List (List Nat))) (keep : List Bool) :
    cellsD perm (bitsK perm) pat keep = cellsK perm (bitsK perm) (maskD pat keep) 0 ∧
    cellsD perm (bitsK perm) pat keep = cellsK perm (bitsK perm) (maskD pat keep) 5 := by
  have G : ∀ h < 5, (fN (idxK perm h) fun r => ifK (Option.rec (motive := fun _ => Bool) false (fun v => v) (getK keep r))
      (mapK (wordK (bitsK perm)) (cellAt pat r)) []) = cel perm (maskD pat keep) (idxOf perm h) ∧
      cel perm (maskD pat keep) (idxOf perm h) = cel perm (maskD pat keep) (5 + idxOf perm h) := by
    intro h hh
    obtain ⟨a, b⟩ := maskD_get pat keep _ (hi h hh)
    unfold cel
    rw [a, b, fN_eq, idxK_eq, optB, mapK_eq, show cellAt pat (idxOf perm h) = pat.getD (idxOf perm h) [] from optD _ _]
    refine ⟨?_, rfl⟩
    cases keep.getD (idxOf perm h) false <;> rfl
  rw [cellsK_eq, cellsK_eq]
  unfold cellsD
  simp only [mapK_eq (fun h => fN (idxK perm h) _), List.map_cons, List.map_nil, Nat.zero_add]
  rw [(G 0 (by decide)).1, (G 1 (by decide)).1, (G 2 (by decide)).1, (G 3 (by decide)).1, (G 4 (by decide)).1]
  refine ⟨rfl, ?_⟩
  rw [(G 0 (by decide)).2, (G 1 (by decide)).2, (G 2 (by decide)).2, (G 3 (by decide)).2, (G 4 (by decide)).2]

theorem supp_cells {perm : List Nat} (hi : ∀ h < 5, idxOf perm h < 5) (t : Nat)
    (ok : allK (fun m => Nat.ble m 31) (mapK (fun h => wordK (bitsK perm) (cellAt (cellAt mSupp t) (idxK perm h))) [0, 1, 2, 3, 4]) = true) :
    okCells (cells10 perm (tabCells t)) = true ∧
    mapK orL (cells10 perm (tabCells t)) = appK (mapK (fun h => wordK (bitsK perm) (cellAt (cellAt mSupp t) (idxK perm h))) [0, 1, 2, 3, 4])
      (mapK (fun h => wordK (bitsK perm) (cellAt (cellAt mSupp t) (idxK perm h))) [0, 1, 2, 3, 4]) := by
  have A : ∀ h, cellAt (cellAt mSupp t) (idxK perm h) = (mSupp.getD t []).getD (idxOf perm h) [] := by
    intro h
    rw [idxK_eq]
    refine (optD _ _).trans ?_
    rw [show cellAt mSupp t = mSupp.getD t [] from optD _ _]
  simp only [A] at ok ⊢
  rw [allK_eq, mapK_eq, List.all_eq_true] at ok
  have V : ∀ h < 5, h ∈ [0, 1, 2, 3, 4] := by intro h hh; simp; omega
  have G : ∀ h < 5, orL (cel perm (tabCells t) (idxOf perm h)) = wordK (bitsK perm) ((mSupp.getD t []).getD (idxOf perm h) []) ∧
      cel perm (tabCells t) (5 + idxOf perm h) = cel perm (tabCells t) (idxOf perm h) ∧ ok31 (cel perm (tabCells t) (idxOf perm h)) := by
    intro h hh
    obtain ⟨a, b⟩ := tab_cells t _ (hi h hh)
    have o := Nat.le_of_ble_eq_true (ok _ (List.mem_map.mpr ⟨h, V h hh, rfl⟩))
    unfold cel
    rw [a, b]
    by_cases q : t < 6
    · rw [ite_eq_left q]
      refine ⟨lor0 _, rfl, fun m hm => ?_⟩
      rw [List.mem_singleton.mp hm]; exact o
    · rw [ite_eq_right q]
      have : mSupp.getD t [] = [] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by show 6 ≤ t; omega)]; rfl
      rw [this]
      exact ⟨rfl, rfl, fun m hm => by cases hm⟩
  have g0 := G 0 (by decide); have g1 := G 1 (by decide); have g2 := G 2 (by decide); have g3 := G 3 (by decide); have g4 := G 4 (by decide)
  unfold cells10
  rw [cellsK_eq, cellsK_eq, appK_eq, appK_eq, mapK_eq, mapK_eq]
  simp only [Nat.zero_add]
  rw [g0.2.1, g1.2.1, g2.2.1, g3.2.1, g4.2.1]
  constructor
  · unfold okCells
    simp only [allK_eq, List.all_eq_true, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    have z : ∀ {c}, ok31 c → ∀ x ∈ c, Nat.ble x 31 = true := fun h x hx => Nat.ble_eq.mpr (h x hx)
    exact ⟨z g0.2.2, z g1.2.2, z g2.2.2, z g3.2.2, z g4.2.2, z g0.2.2, z g1.2.2, z g2.2.2, z g3.2.2, z g4.2.2⟩
  · simp only [List.map_append, List.map_cons, List.map_nil]
    rw [g0.1, g1.1, g2.1, g3.1, g4.1]

theorem mentK_sound {sel1 : List (List (List Nat))} {perm : List Nat} {e : MEntry} (o1 : okCells (cells10 idP sel1) = true)
    (hp : permOK perm (bitsK perm) = true)
    (h : mentK (rowsK (cells10 idP sel1) 0) (mapK orL (cells10 idP sel1)) perm (bitsK perm) (nth perm 0) (nth perm 1) e = true) :
    (e.keep.getD 0 false && midOK sel1 e.pat e.keep e.t perm e.ch) = true := by
  obtain ⟨t, keep, pat, ch⟩ := e
  unfold mentK at h
  dsimp only at h ⊢
  simp only [fL_eq, fLL_eq, fN_eq, rand, Bool.and_eq_true] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  rw [Bool.and_eq_true]
  refine ⟨by rw [← optB]; exact h0, ?_⟩
  obtain ⟨p5, pi, p0⟩ := permOK_sound hp
  obtain ⟨d1, d2⟩ := cellsD_eq pi pat keep
  obtain ⟨s1, s2⟩ := supp_cells pi t h2
  have D : appK (cellsD perm (bitsK perm) pat keep) (cellsD perm (bitsK perm) pat keep) = cells10 perm (maskD pat keep) := by
    unfold cells10; rw [← d1, ← d2]
  have o2 : okCells (cells10 perm (maskD pat keep)) = true := by
    rw [← D, appK_eq]
    unfold okCells at h1 ⊢
    rw [allK_eq] at h1 ⊢
    rw [List.all_append, h1]; rfl
  rw [D, ← s2, appK_eq (rowsK _ _), appK_eq (mapK orL _)] at h3
  have r := RL_app (colour_ok idP idP5 sel1 0 0 (by decide) rfl o1) (colour_ok perm p5 (maskD pat keep) 2 10 (by decide) rfl o2)
  have f := FL_app (full_ok idP idP5 sel1 o1) (full_ok perm p5 (tabCells t) s1)
  unfold midOK midCore
  have e0 := findK_eq 0 0 0 (by decide) rfl 0 r
  have e1 := findK_eq 2 (perm.getD 0 0) (Nat.add 10 (perm.getD 0 0)) p0 rfl 0 r
  have e2 := findK_eq 3 (perm.getD 0 0) (Nat.add 15 (perm.getD 0 0)) p0 rfl 0 r
  rw [Nat.zero_add] at e0 e1 e2
  refine core_sound r f (betasM (rowsM sel1 pat keep perm) perm) (firstRow (rowsM sel1 pat keep perm) 0 0)
    (firstRow (rowsM sel1 pat keep perm) 2 (perm.getD 0 0)) (firstRow (rowsM sel1 pat keep perm) 3 (perm.getD 0 0)) (perm.getD 0 0) (perm.getD 1 0) p0 ?_ ?_ ?_ ch ?_
  · unfold betasM betas; simp
  · unfold betasM betas; simp
  · unfold betasM betas; simp
  · unfold rowsM rows89
    rw [← e0, ← e1, ← e2]
    rw [nthD perm 0, nthD perm 1] at h3
    exact h3

theorem midsK_sound {u : Nat} {perm : List Nat} {g : List MEntry} {wit : List Nat}
    (h : (midsK (sel89.getD u []) perm g && coverM g wit) = true) : groupOK u perm g wit = true := by
  rw [Bool.and_eq_true] at h
  obtain ⟨h, hc⟩ := h
  unfold midsK at h
  simp only [fL_eq, fLL_eq, fN_eq, rand, Bool.and_eq_true, allK_eq, List.all_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  unfold groupOK
  rw [Bool.and_assoc, Bool.and_eq_true, List.all_eq_true]
  exact ⟨fun e he => mentK_sound h1 h2 (h3 e he), hc⟩
end P20.Fast202
