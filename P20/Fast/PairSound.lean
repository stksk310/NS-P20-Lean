module

public import P20.Fast.SingleSound
public import P20.Fast.Pair

@[expose] public section

/-!
# `pairK` is sound

`pairK_sound : pairK … = true → checkPairCase … = true`.
-/
noncomputable section

namespace P20.Fast202
open P20.Chk202 P20.Builder202

theorem fLL_eq {β : Type} : ∀ (xs : List (List Nat)) (k : List (List Nat) → β), fLL xs k = k xs
  | [], _ => rfl
  | x :: xs, k => by
    show fL x (fun x => fLL xs fun ys => k (x :: ys)) = _
    rw [fL_eq, fLL_eq xs]

theorem union_eq : ∀ xs : List Nat, lt32 xs → orL xs = wordsUnion xs ∧ wordsUnion xs < 32
  | [], _ => ⟨rfl, by decide⟩
  | x :: xs, h => by
    have hx := h x (List.mem_cons_self ..)
    obtain ⟨a, b⟩ := union_eq xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨?_, ?_⟩
    · show Nat.lor x (orL xs) = maskOr x (wordsUnion xs)
      rw [a, mOr x hx _ b]
    · show maskOr x (wordsUnion xs) < 32
      rw [mOr x hx _ b]; exact lor_lt hx b

theorem img_eq (p0 p1 p2 p3 p4 m : Nat) (h0 : p0 < 5) (h1 : p1 < 5) (h2 : p2 < 5) (h3 : p3 < 5) (h4 : p4 < 5) (hm : m < 32) :
    maskMapPerm [p0, p1, p2, p3, p4] m =
      imgK [Nat.shiftLeft 1 p0, Nat.shiftLeft 1 p1, Nat.shiftLeft 1 p2, Nat.shiftLeft 1 p3, Nat.shiftLeft 1 p4] m ∧
    maskMapPerm [p0, p1, p2, p3, p4] m < 32 := by
  rw [(shl _ h0).1, (shl _ h1).1, (shl _ h2).1, (shl _ h3).1, (shl _ h4).1]
  have q0 := (shl _ h0).2; have q1 := (shl _ h1).2; have q2 := (shl _ h2).2; have q3 := (shl _ h3).2; have q4 := (shl _ h4).2
  have M : maskMapPerm [p0, p1, p2, p3, p4] m =
      maskOr (if (!noB m 1) = true then bitOf p0 else 0) (maskOr (if (!noB m 2) = true then bitOf p1 else 0)
        (maskOr (if (!noB m 4) = true then bitOf p2 else 0) (maskOr (if (!noB m 8) = true then bitOf p3 else 0) (if (!noB m 16) = true then bitOf p4 else 0)))) := by
    unfold maskMapPerm
    rw [mHas m hm 0 (by decide), mHas m hm 1 (by decide), mHas m hm 2 (by decide), mHas m hm 3 (by decide), mHas m hm 4 (by decide)]
    rfl
  have N : imgK [bitOf p0, bitOf p1, bitOf p2, bitOf p3, bitOf p4] m =
      (fun r0 => ifK (noB m 1) r0 (Nat.lor (bitOf p0) r0)) ((fun r1 => ifK (noB m 2) r1 (Nat.lor (bitOf p1) r1))
       ((fun r2 => ifK (noB m 4) r2 (Nat.lor (bitOf p2) r2)) ((fun r3 => ifK (noB m 8) r3 (Nat.lor (bitOf p3) r3))
        (ifK (noB m 16) 0 (Nat.lor (bitOf p4) 0))))) := rfl
  rw [M, N]
  generalize bitOf p0 = a at *; generalize bitOf p1 = b at *; generalize bitOf p2 = c at *; generalize bitOf p3 = d at *; generalize bitOf p4 = e at *
  have st : ∀ (t : Bool) (v r r' : Nat), v < 32 → r = r' ∧ r < 32 →
      maskOr (if (!t) = true then v else 0) r = ifK t r' (Nat.lor v r') ∧ maskOr (if (!t) = true then v else 0) r < 32 := by
    intro t v r r' hv ⟨e, hr⟩
    subst e
    cases t
    · show maskOr v r = Nat.lor v r ∧ maskOr v r < 32
      rw [mOr v hv r hr]; exact ⟨rfl, lor_lt hv hr⟩
    · show maskOr 0 r = r ∧ maskOr 0 r < 32
      rw [mOr 0 (by decide) r hr, lor0']; exact ⟨rfl, hr⟩
  refine st _ _ _ _ q0 (st _ _ _ _ q1 (st _ _ _ _ q2 (st _ _ _ _ q3 ?_)))
  cases noB m 16
  · exact ⟨(lor0 e).symm, q4⟩
  · exact ⟨rfl, (by decide : 0 < 32)⟩

theorem sgl {α : Type} (h : Nat) (hh : h < 32) (z : Nat) (hz : z < 5) (A B : α) :
    (match maskSingle h with | some z' => if Nat.beq z' z = true then A else B | none => B) = if Nat.beq h (2 ^ z) = true then A else B := by
  have e := mSing h hh z hz
  cases hm : maskSingle h with
  | none => rw [hm] at e; dsimp only at e; rw [← e]; rfl
  | some z' => rw [hm] at e; dsimp only at e; rw [← e]

theorem fold20 (G : Nat → Nat → Nat → Nat) (a h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 : Nat) :
    (List.range 20).foldl (fun acc j => G j (getAtD [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9] j 0) acc) a =
      (G 19 g9 (G 18 g8 (G 17 g7 (G 16 g6 (G 15 g5 (G 14 g4 (G 13 g3 (G 12 g2 (G 11 g1 (G 10 g0 (G 9 h9 (G 8 h8 (G 7 h7 (G 6 h6 (G 5 h5 (G 4 h4 (G 3 h3 (G 2 h2 (G 1 h1 (G 0 h0 a)))))))))))))))))))) := rfl

theorem any20 (G : Nat → Bool) (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 : Nat) :
    (List.range 20).any (fun j => G (getAtD [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9] j 0)) =
      ((G h0 || G h1 || G h2 || G h3 || G h4) || ((G h5 || G h6 || G h7 || G h8 || G h9) ||
       ((G g0 || G g1 || G g2 || G g3 || G g4) || (G g5 || G g6 || G g7 || G g8 || G g9)))) := by
  rw [show List.range 20 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] from rfl]
  simp only [List.any_cons, List.any_nil, getAtD, getAt, Bool.or_false, Bool.or_assoc]

theorem A5 : ∀ b0 b1 b2 b3 b4 : Bool, (b0 || b1 || b2 || b3 || b4) = !(Nat.beq (pk b0 b1 b2 b3 b4) 0) := by decide +kernel
theorem nz : ∀ a < 32, ∀ b < 32, (!(Nat.beq a 0) || !(Nat.beq b 0)) = !(Nat.beq (Nat.lor a b) 0) := by decide +kernel

/-- the two-word part -/
def tw (Z : Nat) (ws : List Nat) (h : Nat) : Bool := Nat.ble 2 ws.length && one (low h) && !noB h Z

theorem twoK_eq (Z : Nat) : ∀ (ws : List (List Nat)) (hs : List Nat) (a : Nat), a < 32 → lt32 hs →
    (ws.zip hs).foldl (fun acc p => if tw Z p.1 p.2 = true then maskOr acc p.2 else acc) a = Nat.lor a (twoK Z ws hs) ∧
      twoK Z ws hs < 32
  | [], hs, a, _, _ => ⟨(lor0 a).symm, by show 0 < 32; decide⟩
  | w :: ws, [], a, _, _ => ⟨(lor0 a).symm, by show 0 < 32; decide⟩
  | w :: ws, h :: hs, a, ha, hl => by
    have hh := hl h (List.mem_cons_self ..)
    have hl' : lt32 hs := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have T : twoK Z (w :: ws) (h :: hs) = ifK (tw Z w h) (Nat.lor h (twoK Z ws hs)) (twoK Z ws hs) := by
      show ifK (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (notK (noB h Z)) (one (low h)))
        (List.rec (motive := fun _ => Bool) false (fun _ t _ => List.rec (motive := fun _ => Bool) false (fun _ _ _ => true) t) w)) _ _ = _
      rw [rand, rand, notK_eq]
      unfold tw
      rcases w with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> cases one (low h) <;> cases noB h Z <;> rfl
    rw [List.zip_cons_cons, List.foldl_cons, T]
    dsimp only
    cases tw Z w h with
    | true =>
      simp only [ite_true]
      rw [mOr a ha h hh]
      obtain ⟨e, l⟩ := twoK_eq Z ws hs _ (lor_lt ha hh) hl'
      rw [e, lorA]
      exact ⟨rfl, lor_lt hh l⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact twoK_eq Z ws hs a ha hl'
end P20.Fast202

namespace P20.Fast202
open P20.Chk202 P20.Builder202

theorem fold20w (G : List Nat → Nat → Nat → Nat) (a : Nat) (ws : List (List Nat)) (hs : List Nat) (hw : ws.length = 20) (hn : hs.length = 20) :
    (List.range 20).foldl (fun acc j => G (getAtD ws j []) (getAtD hs j 0) acc) a =
      (ws.zip hs).foldl (fun acc p => G p.1 p.2 acc) a := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, rfl⟩ := list20 hs hn
  match ws, hw with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

theorem rowP (hi : List Nat) (hl : lt32 hi) (z km bm : Nat) (hz : z < 5) (hkm : km < 32) (hbm : bm < 32)
    (act : Bool) (l0 l1 l2 l3 : Nat) (c w u : Nat) (hc : c < 20) (hw : w < 32) (hbz : noB w (2 ^ z) = false)
    (hs : one (getAtD hi c 0) = false → (List.range 5).any (fun h =>
              !(Nat.beq (Nat.add (Nat.mul (Nat.div c 5) 5) h) c) &&
              match maskSingle (getAtD hi (Nat.add (Nat.mul (Nat.div c 5) 5) h) 0) with
              | some z' => Nat.beq z' z
              | none => false) = !(Nat.beq (nth [l0, l1, l2, l3] (Nat.div c 5)) 0))
    (tl er : List Edge) (F : List Edge → List Nat × List Edge) (vv : List Nat)
    (hF : ∀ e, F e = (vv, e.reverse ++ tl)) :
    let hc := getAtD hi c 0
    (if Nat.beq (maskPop hc) 1 then
          let e := ⟨BETA, u, OFF⟩ :: ⟨u, BETA, OFF⟩ :: ⟨u, ZERO, Nat.add OFF 2⟩ :: er
          F e
        else
          let isSingleW := Nat.beq (maskPop w) 1
          let minV := if isSingleW then 2 else 1
          let e1 : List Edge := ⟨u, ZERO, Nat.add OFF minV⟩ :: er
          let e2 := if isSingleW then ⟨BETA, u, Nat.sub OFF 1⟩ :: ⟨u, BETA, Nat.add OFF 1⟩ :: e1 else e1
          let layer := Nat.div c 5
          let sameLayerPure :=
            Nat.ble c 19 &&
            (List.range 5).any fun h =>
              let j := Nat.add (Nat.mul layer 5) h
              !(Nat.beq j c) &&
              match maskSingle (getAtD hi j 0) with
              | some z' => Nat.beq z' z
              | none => false
          let missK := !(maskSubEq km hc)
          let missB := !(maskSubEq bm hc) || (act && Nat.beq (maskPop hc) 2)
          let e3 :=
            if missK || sameLayerPure then ⟨BETA, u, Nat.add OFF 1⟩ :: e2
            else if missB then ⟨BETA, u, OFF⟩ :: e2
            else e2
          F e3) = (vv, er.reverse ++ rowEP hi (2 ^ z) km bm act l0 l1 l2 l3 c w u tl) := by
  intro hc'
  have hh : hc' < 32 := getD_lt hl c
  dsimp only
  have c19 : Nat.ble c 19 = true := Nat.ble_eq.mpr (by omega)
  rw [mPop1 _ hh, mPop1 _ hw, mPop2 _ hh, mSubE _ hkm _ hh, mSubE _ hbm _ hh, c19, Bool.true_and]
  have R : rowEP hi (2 ^ z) km bm act l0 l1 l2 l3 c w u tl =
      ifK (one hc') (⟨u, 0, 66⟩ :: ⟨u, 1, 64⟩ :: ⟨1, u, 64⟩ :: tl)
      ((fun tl => ifK (one w) (⟨u, 0, 66⟩ :: ⟨u, 1, 65⟩ :: ⟨1, u, 63⟩ :: tl) (⟨u, 0, 65⟩ :: tl))
        (ifK (!(subE km hc') || !(Nat.beq (nth [l0, l1, l2, l3] (Nat.div c 5)) 0)) (⟨1, u, 65⟩ :: tl)
          (ifK (!(subE bm hc') || (act && one (low hc'))) (⟨1, u, 64⟩ :: tl) tl))) := by
    unfold rowEP
    simp only [fN_eq, rand, ror, notK_eq, nth_eq]
    rfl
  rw [R]
  cases ho : one hc' with
  | true => simp [hF, ifK, OFF, ZERO, BETA]
  | false =>
    rw [hs ho]
    generalize (!(subE km hc') || !(Nat.beq (nth [l0, l1, l2, l3] (Nat.div c 5)) 0)) = A
    generalize (!(subE bm hc') || (act && one (low hc'))) = B
    cases one w <;> cases A <;> cases B <;> simp [hF, ifK, OFF, ZERO, BETA]

theorem goP (hi : List Nat) (hl : lt32 hi) (z km bm : Nat) (hz : z < 5) (hkm : km < 32) (hbm : bm < 32)
    (act : Bool) (l0 l1 l2 l3 : Nat)
    (hs : ∀ c < 20, one (getAtD hi c 0) = false → (List.range 5).any (fun h =>
              !(Nat.beq (Nat.add (Nat.mul (Nat.div c 5) 5) h) c) &&
              match maskSingle (getAtD hi (Nat.add (Nat.mul (Nat.div c 5) 5) h) 0) with
              | some z' => Nat.beq z' z
              | none => false) = !(Nat.beq (nth [l0, l1, l2, l3] (Nat.div c 5)) 0)) :
    ∀ (raw : List (Nat × Nat)) (n : Nat) (vr : List Nat) (er : List Edge), rowOK raw 20 →
    buildPairAxis.go hi z km bm act raw n vr er =
      (vr.reverse ++ varsK (fun _ w => w) (2 ^ z) raw n,
       er.reverse ++ edgesK (fun _ w => w) (rowEP hi (2 ^ z) km bm act l0 l1 l2 l3) (2 ^ z) raw n)
  | [], n, vr, er, _ => by
    show (_, _) = (_ ++ [], _ ++ [])
    rw [List.append_nil, List.append_nil]
  | (c, w) :: raw, n, vr, er, hr => by
    have hcw := hr (c, w) (List.mem_cons_self ..)
    have hr' : rowOK raw 20 := fun r h => hr r (List.mem_cons_of_mem _ h)
    rw [buildPairAxis.go.eq_def, edges_cons]
    dsimp only
    rw [mHas _ hcw.2 z hz, Bool.not_not]
    show _ = (_ ++ ifK (noB w (2 ^ z)) (0 :: varsK (fun _ w => w) (2 ^ z) raw n) (n :: varsK (fun _ w => w) (2 ^ z) raw (Nat.succ n)), _)
    cases hb : noB w (2 ^ z) with
    | true =>
      simp only [ite_true]
      rw [goP hi hl z km bm hz hkm hbm act l0 l1 l2 l3 hs raw _ _ _ hr']
      simp only [List.reverse_cons, List.append_assoc]
      rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine (rowP hi hl z km bm hz hkm hbm act l0 l1 l2 l3 c w n hcw.1 hcw.2 hb (hs c hcw.1) _ er
        (fun e => buildPairAxis.go hi z km bm act raw (Nat.add n 1) (n :: vr) e) _
        (fun e => goP hi hl z km bm hz hkm hbm act l0 l1 l2 l3 hs raw _ _ e hr')).trans ?_
      refine Prod.ext ?_ ?_
      · simp only [List.reverse_cons, List.append_assoc]; rfl
      · rfl
end P20.Fast202

namespace P20.Fast202
open P20.Chk202 P20.Builder202

theorem onePow : ∀ z < 5, one (2 ^ z) = true := by decide +kernel
theorem go3 {hi : List Nat} {z k k' b b' : Nat} {a a' : Bool} {raw : List (Nat × Nat)} {n : Nat} {v : List Nat} {e : List Edge}
    (h1 : k = k') (h2 : b = b') (h3 : a = a') : buildPairAxis.go hi z k b a raw n v e = buildPairAxis.go hi z k' b' a' raw n v e := by
  rw [h1, h2, h3]

theorem axisP_eq (ws : List (List Nat)) (hi : List Nat) (hl : lt32 hi) (hw : ws.length = 20) (hn : hi.length = 20)
    (raw : List (Nat × Nat)) (hr : rowOK raw 20) (z : Nat) (hz : z < 5) :
    buildPairAxis ws hi none raw z = (varsK (fun _ w => w) (2 ^ z) raw 2, axisP ws hi raw z (2 ^ z)) := by
  have hv := getD_lt hl
  have hZ := (bitLt z hz).2
  have E1 : ∀ (A : Nat → Nat → Nat) (a : Nat), (List.range 20).foldl (fun acc j =>
      match maskSingle (getAtD hi j 0) with | some z' => if Nat.beq z' z then A j acc else acc | none => acc) a =
      (List.range 20).foldl (fun acc j => (fun j x acc => if Nat.beq x (2 ^ z) = true then A j acc else acc) j (getAtD hi j 0) acc) a := by
    intro A a
    congr 1
    funext acc j
    exact sgl _ (hv j) z hz _ _
  have E2 : ∀ a, a < 32 → (List.range 20).foldl (fun acc j =>
      let hj := getAtD hi j 0
      if Nat.ble 2 (getAtD ws j []).length && Nat.beq (maskPop hj) 2 && hasBit hj z then maskOr acc hj else acc) a = Nat.lor a (twoK (2 ^ z) ws hi) := by
    intro a ha
    refine Eq.trans ?_ (twoK_eq (2 ^ z) ws hi a ha hl).1
    refine Eq.trans ?_ (fold20w (fun w h acc => if tw (2 ^ z) w h = true then maskOr acc h else acc) a ws hi hw hn)
    congr 1
    funext acc j
    dsimp only
    unfold tw
    rw [mPop2 _ (hv j), mHas _ (hv j) z hz]
  have tw_lt := (twoK_eq (2 ^ z) ws hi 0 (by decide) hl).2
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, e⟩ := list20 hi hn
  have t0 : takeK hi 5 = [h0, h1, h2, h3, h4] := by rw [e]; rfl
  have t1 : takeK (skipK 5 hi) 5 = [h5, h6, h7, h8, h9] := by rw [e]; rfl
  have t2 : takeK (skipK 10 hi) 5 = [g0, g1, g2, g3, g4] := by rw [e]; rfl
  have t3 : skipK 15 hi = [g5, g6, g7, g8, g9] := by rw [e]; rfl
  have p0 := pure_lt (2 ^ z) h0 h1 h2 h3 h4
  have p1 := pure_lt (2 ^ z) h5 h6 h7 h8 h9
  have p2 := pure_lt (2 ^ z) g0 g1 g2 g3 g4
  have p3 := pure_lt (2 ^ z) g5 g6 g7 g8 g9
  have K : (List.range 20).foldl (fun acc j =>
      match maskSingle (getAtD hi j 0) with | some z' => if Nat.beq z' z then maskOr acc (bitOf (Nat.mod j 5)) else acc | none => acc) 0 =
      Nat.lor (pureK (2 ^ z) [h0, h1, h2, h3, h4]) (Nat.lor (pureK (2 ^ z) [h5, h6, h7, h8, h9])
        (Nat.lor (pureK (2 ^ z) [g0, g1, g2, g3, g4]) (pureK (2 ^ z) [g5, g6, g7, g8, g9]))) := by
    rw [E1 (fun j acc => maskOr acc (bitOf (Nat.mod j 5))) 0, e]
    refine (fold20 (fun j x acc => if Nat.beq x (2 ^ z) = true then maskOr acc (bitOf (Nat.mod j 5)) else acc) 0 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 g0 g1 g2 g3 g4 g5 g6 g7 g8 g9).trans ?_
    rw [← lorA, ← lorA]
    simp only [pk_eq] at p0 p1 p2 p3 ⊢
    rw [← P5 _ (lor_lt (lor_lt p0 p1) p2), ← P5 _ (lor_lt p0 p1), ← P5 _ p0]
    rw [← lor0' (pk (Nat.beq h0 _) _ _ _ _), ← P5 _ (by decide : 0 < 32)]
    rfl
  have B : ∀ a, a < 32 → (List.range 20).foldl (fun acc j =>
      match maskSingle (getAtD hi j 0) with | some z' => if Nat.beq z' z then maskOr acc (getAtD hi (Nat.add (Nat.mul (Nat.div j 5) 5) z) 0) else acc | none => acc) a =
      Nat.lor a (Nat.lor (ifK (Nat.beq (pureK (2 ^ z) [h0, h1, h2, h3, h4]) 0) 0 (getAtD hi z 0))
        (Nat.lor (ifK (Nat.beq (pureK (2 ^ z) [h5, h6, h7, h8, h9]) 0) 0 (getAtD hi (Nat.add 5 z) 0))
        (Nat.lor (ifK (Nat.beq (pureK (2 ^ z) [g0, g1, g2, g3, g4]) 0) 0 (getAtD hi (Nat.add 10 z) 0))
         (ifK (Nat.beq (pureK (2 ^ z) [g5, g6, g7, g8, g9]) 0) 0 (getAtD hi (Nat.add 15 z) 0))))) := by
    intro a ha
    rw [E1 (fun j acc => maskOr acc (getAtD hi (Nat.add (Nat.mul (Nat.div j 5) 5) z) 0)) a]
    have v0 := hv z; have v1 := hv (Nat.add 5 z); have v2 := hv (Nat.add 10 z); have v3 := hv (Nat.add 15 z)
    have z0 : getAtD hi (Nat.add 0 z) 0 = getAtD hi z 0 := by rw [show Nat.add 0 z = z from Nat.zero_add z]
    have F : ∀ (V : Nat → Nat), (List.range 20).foldl (fun acc j => (fun j x acc => if Nat.beq x (2 ^ z) = true then maskOr acc (V (Nat.div j 5)) else acc) j (getAtD hi j 0) acc) a =
        U (Nat.beq g9 (2 ^ z)) (U (Nat.beq g8 (2 ^ z)) (U (Nat.beq g7 (2 ^ z)) (U (Nat.beq g6 (2 ^ z)) (U (Nat.beq g5 (2 ^ z))
        (U (Nat.beq g4 (2 ^ z)) (U (Nat.beq g3 (2 ^ z)) (U (Nat.beq g2 (2 ^ z)) (U (Nat.beq g1 (2 ^ z)) (U (Nat.beq g0 (2 ^ z))
        (U (Nat.beq h9 (2 ^ z)) (U (Nat.beq h8 (2 ^ z)) (U (Nat.beq h7 (2 ^ z)) (U (Nat.beq h6 (2 ^ z)) (U (Nat.beq h5 (2 ^ z))
        (U (Nat.beq h4 (2 ^ z)) (U (Nat.beq h3 (2 ^ z)) (U (Nat.beq h2 (2 ^ z)) (U (Nat.beq h1 (2 ^ z)) (U (Nat.beq h0 (2 ^ z)) a
         (V 0)) (V 0)) (V 0)) (V 0)) (V 0)) (V 1)) (V 1)) (V 1)) (V 1)) (V 1)) (V 2)) (V 2)) (V 2)) (V 2)) (V 2)) (V 3)) (V 3)) (V 3)) (V 3)) (V 3) := by
      intro V
      rw [e]
      exact fold20 (fun j x acc => if Nat.beq x (2 ^ z) = true then maskOr acc (V (Nat.div j 5)) else acc) a h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 g0 g1 g2 g3 g4 g5 g6 g7 g8 g9
    refine (F (fun q => getAtD hi (Nat.add (Nat.mul q 5) z) 0)).trans ?_
    simp only [pk_eq]
    have i0 := ik_lt (Nat.beq (pk (Nat.beq h0 (2 ^ z)) (Nat.beq h1 (2 ^ z)) (Nat.beq h2 (2 ^ z)) (Nat.beq h3 (2 ^ z)) (Nat.beq h4 (2 ^ z))) 0) _ v0
    have i1 := ik_lt (Nat.beq (pk (Nat.beq h5 (2 ^ z)) (Nat.beq h6 (2 ^ z)) (Nat.beq h7 (2 ^ z)) (Nat.beq h8 (2 ^ z)) (Nat.beq h9 (2 ^ z))) 0) _ v1
    have i2 := ik_lt (Nat.beq (pk (Nat.beq g0 (2 ^ z)) (Nat.beq g1 (2 ^ z)) (Nat.beq g2 (2 ^ z)) (Nat.beq g3 (2 ^ z)) (Nat.beq g4 (2 ^ z))) 0) _ v2
    rw [← lorA, ← lorA, ← lorA, ← V5 _ _ (lor_lt (lor_lt (lor_lt ha i0) i1) i2) v3, ← V5 _ _ (lor_lt (lor_lt ha i0) i1) v2,
      ← V5 _ _ (lor_lt ha i0) v1, ← V5 _ _ ha v0, ← z0]
  have A : (List.range 20).any (fun j => match maskSingle (getAtD hi j 0) with | some z' => Nat.beq z' z | none => false) =
      !(Nat.beq (Nat.lor (pureK (2 ^ z) [h0, h1, h2, h3, h4]) (Nat.lor (pureK (2 ^ z) [h5, h6, h7, h8, h9])
        (Nat.lor (pureK (2 ^ z) [g0, g1, g2, g3, g4]) (pureK (2 ^ z) [g5, g6, g7, g8, g9])))) 0) := by
    have : (fun j => match maskSingle (getAtD hi j 0) with | some z' => Nat.beq z' z | none => false) = fun j => (fun x => Nat.beq x (2 ^ z)) (getAtD hi j 0) := by
      funext j; exact mSing _ (hv j) z hz
    rw [this, e, any20 (fun x => Nat.beq x (2 ^ z))]
    rw [A5 (Nat.beq h0 (2 ^ z)) (Nat.beq h1 (2 ^ z)) (Nat.beq h2 (2 ^ z)) (Nat.beq h3 (2 ^ z)) (Nat.beq h4 (2 ^ z)), A5 (Nat.beq h5 (2 ^ z)) (Nat.beq h6 (2 ^ z)) (Nat.beq h7 (2 ^ z)) (Nat.beq h8 (2 ^ z)) (Nat.beq h9 (2 ^ z)), A5 (Nat.beq g0 (2 ^ z)) (Nat.beq g1 (2 ^ z)) (Nat.beq g2 (2 ^ z)) (Nat.beq g3 (2 ^ z)) (Nat.beq g4 (2 ^ z)), A5 (Nat.beq g5 (2 ^ z)) (Nat.beq g6 (2 ^ z)) (Nat.beq g7 (2 ^ z)) (Nat.beq g8 (2 ^ z)) (Nat.beq g9 (2 ^ z)), ← pk_eq, ← pk_eq, ← pk_eq, ← pk_eq, nz _ p2 _ p3, nz _ p1 _ (lor_lt p2 p3), nz _ p0 _ (lor_lt p1 (lor_lt p2 p3))]
  have S : ∀ c < 20, one (getAtD hi c 0) = false → (List.range 5).any (fun h =>
              !(Nat.beq (Nat.add (Nat.mul (Nat.div c 5) 5) h) c) &&
              match maskSingle (getAtD hi (Nat.add (Nat.mul (Nat.div c 5) 5) h) 0) with
              | some z' => Nat.beq z' z
              | none => false) = !(Nat.beq (nth [pureK (2 ^ z) [h0, h1, h2, h3, h4], pureK (2 ^ z) [h5, h6, h7, h8, h9],
                pureK (2 ^ z) [g0, g1, g2, g3, g4], pureK (2 ^ z) [g5, g6, g7, g8, g9]] (Nat.div c 5)) 0) := by
    intro c hc ho
    have q : (fun h => !(Nat.beq (Nat.add (Nat.mul (Nat.div c 5) 5) h) c) &&
              match maskSingle (getAtD hi (Nat.add (Nat.mul (Nat.div c 5) 5) h) 0) with
              | some z' => Nat.beq z' z
              | none => false) = fun h => Nat.beq (getAtD hi (Nat.add (Nat.mul (Nat.div c 5) 5) h) 0) (2 ^ z) := by
      funext h
      refine (congrArg (_ && ·) (mSing _ (hv _) z hz)).trans ?_
      cases hq : Nat.beq (Nat.add (Nat.mul (Nat.div c 5) 5) h) c with
      | false => rfl
      | true =>
        rw [Nat.eq_of_beq_eq_true hq]
        cases hx : Nat.beq (getAtD hi c 0) (2 ^ z) with
        | false => rfl
        | true =>
          rw [Nat.eq_of_beq_eq_true hx] at ho
          exact absurd ho (by rw [onePow z hz]; decide)
    rw [q]
    have h4 : Nat.div c 5 < 4 := Nat.div_lt_of_lt_mul (by omega)
    generalize Nat.div c 5 = y at *
    rw [show List.range 5 = [0, 1, 2, 3, 4] from rfl]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [← Bool.or_assoc, ← Bool.or_assoc, ← Bool.or_assoc]
    refine (A5 ..).trans ?_
    rw [e]
    match y, h4 with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
  clear e
  have v0 := ik_lt (Nat.beq (pureK (2 ^ z) [h0, h1, h2, h3, h4]) 0) _ (hv z)
  have v1 := ik_lt (Nat.beq (pureK (2 ^ z) [h5, h6, h7, h8, h9]) 0) _ (hv (Nat.add 5 z))
  have v2 := ik_lt (Nat.beq (pureK (2 ^ z) [g0, g1, g2, g3, g4]) 0) _ (hv (Nat.add 10 z))
  have v3 := ik_lt (Nat.beq (pureK (2 ^ z) [g5, g6, g7, g8, g9]) 0) _ (hv (Nat.add 15 z))
  have pk := lor_lt p0 (lor_lt p1 (lor_lt p2 p3))
  have vv := lor_lt v0 (lor_lt v1 (lor_lt v2 v3))
  have bl := lor_lt (lor_lt hZ pk) vv
  have BB := (E2 _ bl).trans ((lorC _ _).trans (congrArg (Nat.lor _) (lorA _ _ _)))
  conv at BB => lhs; rw [← B _ (lor_lt hZ pk), ← mOr _ hZ _ pk, ← K]; arg 2; arg 2; arg 1; rw [← (bitLt z hz).1]
  refine (go3 K BB A : buildPairAxis ws hi none raw z = _).trans ?_
  unfold axisP
  rw [t0, t1, t2, t3]
  simp only [fN_eq, fB_eq, nth_eq, notK_eq]
  exact goP hi hl z _ _ hz pk (lor_lt tw_lt (lor_lt hZ (lor_lt pk vv))) _ _ _ _ _ S raw 2 [] _ hr
end P20.Fast202

namespace P20.Fast202
open P20.Chk202 P20.Builder202

theorem rawP_eq (ws : List (List Nat)) (hn : ws.length = 20) : rawK ws 0 = pairRawRows ws none := by
  have R : ∀ (x : List Nat) (t : List (List Nat)) (n : Nat), rawK (x :: t) n = x.map (fun w => (n, w)) ++ rawK t (Nat.succ n) := by
    intro x t n
    show appK (mapK _ x) _ = _
    rw [appK_eq, mapK_eq]; rfl
  have R0 : ∀ n, rawK [] n = [] := fun _ => rfl
  match ws, hn with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ =>
    simp [pairRawRows, R, R0, List.range, List.range.loop, getAtD, getAt]

theorem cellOK : ∀ (ws : List (List Nat)), (∀ x ∈ ws, lt32 x) → ∀ c, lt32 (getAtD ws c []) := by
  intro ws
  induction ws with
  | nil => intro _ c x hx; cases hx
  | cons y ys ih =>
    intro h c
    cases c with
    | zero => exact h y (List.mem_cons_self ..)
    | succ c => exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) c

theorem rawP_ok (ws : List (List Nat)) (hw : ∀ x ∈ ws, lt32 x) : rowOK (pairRawRows ws none) 20 := by
  have G : ∀ cs : List Nat, (∀ c ∈ cs, c < 20) → rowOK (cs.foldr (fun c acc => (getAtD ws c []).map (fun w => (c, w)) ++ acc) []) 20 := by
    intro cs
    induction cs with
    | nil => intro _ r hr; cases hr
    | cons c cs ih =>
      intro hc r hr
      rcases List.mem_append.mp hr with h | h
      · obtain ⟨w, hw', rfl⟩ := List.mem_map.mp h
        exact ⟨hc c (List.mem_cons_self ..), cellOK ws hw c w hw'⟩
      · exact ih (fun x hx => hc x (List.mem_cons_of_mem _ hx)) r h
  exact G (List.range 20) (fun c hc => List.mem_range.mp hc)

theorem cellW_eq (ws : List (List Nat)) (n : Nat) : cellW ws n = getAtD ws n [] := by
  unfold cellW getAtD; rw [getK_eq]; cases getAt ws n <;> rfl

theorem tr_eq (perm : List Nat) (hp : perm.length = 5) (h5 : ∀ x ∈ perm, x < 5) (ws : List (List Nat)) (hw : ∀ x ∈ ws, lt32 x) :
    appK (trK perm (mapK (fun p => Nat.shiftLeft 1 p) perm) ws 0) (trK perm (mapK (fun p => Nat.shiftLeft 1 p) perm) ws 5) =
      translateWords10 ws perm ∧ ∀ x ∈ translateWords10 ws perm, lt32 x := by
  have M : ∀ m < 32, maskMapPerm perm m = imgK (mapK (fun p => Nat.shiftLeft 1 p) perm) m ∧ maskMapPerm perm m < 32 := by
    match perm, hp with
    | [p0, p1, p2, p3, p4], _ =>
      intro m hm
      exact img_eq p0 p1 p2 p3 p4 m (h5 _ (by simp)) (h5 _ (by simp)) (h5 _ (by simp)) (h5 _ (by simp)) (h5 _ (by simp)) hm
  have C : ∀ n, mapK (imgK (mapK (fun p => Nat.shiftLeft 1 p) perm)) (cellW ws n) = (getAtD ws n []).map (maskMapPerm perm) := by
    intro n
    rw [mapK_eq, cellW_eq]
    exact List.map_congr_left (fun m hm => (M m (cellOK ws hw n m hm)).1.symm)
  refine ⟨?_, ?_⟩
  · unfold trK translateWords10
    simp only [C]
    rfl
  · have D : ∀ n, lt32 ((getAtD ws n []).map (maskMapPerm perm)) := by
      intro n y hy
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hy
      exact (M m (cellOK ws hw n m hm)).2
    intro x hx
    simp only [translateWords10, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact D _

theorem pairK_sound {wA wB : List (List Nat)} {perm : List Nat} {isMid se : Bool} {ex : Option (Nat × Nat)} {tr : List Step}
    (h : pairK wA wB perm isMid se ex tr = true) : checkPairCase wA wB perm isMid se ex tr = true := by
  cases ex with
  | some v => exact h
  | none =>
    unfold pairK at h
    dsimp only at h
    simp only [rand, Bool.and_eq_true, lenK_eq, allK_eq, List.all_eq_true] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h⟩ := h
    have n1 := Nat.eq_of_beq_eq_true h1
    have n3 := Nat.eq_of_beq_eq_true h3
    have p5 : ∀ x ∈ perm, x < 5 := fun x hx => Nat.lt_succ_of_le (Nat.le_of_ble_eq_true (h4 x hx))
    have a32 : ∀ ws ∈ wA, lt32 ws := fun ws hs x hx => Nat.lt_succ_of_le (Nat.le_of_ble_eq_true (h5 ws hs x hx))
    have b32 : ∀ ws ∈ wB, lt32 ws := fun ws hs x hx => Nat.lt_succ_of_le (Nat.le_of_ble_eq_true (h6 ws hs x hx))
    obtain ⟨T, t32⟩ := tr_eq perm n3 p5 wB b32
    unfold buildPK at h
    rw [fL_eq, fLL_eq, T, fL_eq] at h
    dsimp only at h
    rw [appK_eq wA] at h
    have w32 : ∀ x ∈ wA ++ translateWords10 wB perm, lt32 x := by
      intro x hx
      rcases List.mem_append.mp hx with q | q
      · exact a32 x q
      · exact t32 x q
    have H : appK (mapK orL wA) (mapK orL (translateWords10 wB perm)) = (wA ++ translateWords10 wB perm).map wordsUnion := by
      rw [appK_eq, mapK_eq, mapK_eq, ← List.map_append]
      exact List.map_congr_left (fun x hx => (union_eq x (w32 x hx)).1)
    have hl : lt32 ((wA ++ translateWords10 wB perm).map wordsUnion) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact (union_eq x (w32 x hx)).2
    have hw : (wA ++ translateWords10 wB perm).length = 20 := by rw [List.length_append, n1]; rfl
    rw [H, rawP_eq _ hw] at h
    have hr := rawP_ok _ w32
    unfold checkPairCase buildPair
    dsimp only
    generalize wA ++ translateWords10 wB perm = ws at *
    have hn : (ws.map wordsUnion).length = 20 := by rw [List.length_map, hw]
    have A := axisP_eq ws _ hl hw hn _ hr
    show checkTrace ⟨_, _, ws.map wordsUnion, zipRows5 _ (buildPairAxis ws (ws.map wordsUnion) none (pairRawRows ws none) 0).1 _ _ _ _⟩ _ tr = true
    dsimp only [pairHiMask]
    rw [A 0 (by decide), A 1 (by decide), A 2 (by decide), A 3 (by decide), A 4 (by decide)]
    dsimp only
    rw [← specK_eq (fun _ w => w) (pairRawRows ws none) 2 2 2 2 2] at h
    exact traceK_sound _ _ _ h
end P20.Fast202
