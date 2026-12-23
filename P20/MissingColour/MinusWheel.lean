module

public import P20.MissingColour.Envelope

@[expose] public section

namespace P20.NS
variable (S : NS) {p v h : Int} {x : Ix5 → Int} {A B : Ix5 → Nat}

theorem envPF (t : S.Wheel x p) (hp : S.P p) (mid : S.Mid p)
    (r : WheelRows x p A B) (m : WMinus x p) : S.P (env5 x p A) := by
  have k (i) : S.mem (rem5 x A B i) := S.mult_mem (t.atom _).1 _
  refine ⟨(S.pfAtoms _).mpr ⟨S.envGap t mid r,?_⟩,?_⟩
  · intro z hz
    obtain ⟨i,e⟩ := t.all z hz
    subst z
    rw [envRow r m i]
    exact S.add (S.add (S.mult_mem (t.atom _).1 _) (k _)) (k _)
  intro e
  have s := S.sum5Mem (w:=left5 x A) (fun i => S.mult_mem (t.atom _).1 _)
  unfold env5 at e
  unfold Mid at mid
  exact hp.1.1 (S.via s (by omega))

theorem minusZero (t : S.Wheel x p) (hp : S.P p) (mid : S.Mid p)
    (r : WheelRows x p A B) (m : WMinus x p) (i)
    (z : excess5 A B (i+3)=0) (e : S.Entry v h (x (i+2))) : v=env5 x p A := by
  have u := envRow r m (i+1)
  have w := envRow r m (i+2)
  rw [(by decide : ∀ i : Ix5, i+1+4=i) i,(by decide : ∀ i : Ix5, i+1+2=i+3) i] at u
  rw [(by decide : ∀ i : Ix5, i+2+4=i+1) i] at w
  have zero : rem5 x A B (i+3)=0 := by unfold rem5 right5; rw [z,zeroMult]
  have d := excessValue r m (i+1)
  have k (j) : S.mem (rem5 x A B j) := S.mult_mem (t.atom _).1 _
  have y := S.add (S.add (S.mult_mem (t.atom (i+1+1+1)).1 (A (i+1+1))) (t.atom (i+1+2)).1)
    (S.add (k (i+2)) (k (i+2+2)))
  unfold left5 at d
  have next : S.Uses (mult (x (i+2)) (B i+1)) (x (i+1)) := by
    rw [nextMult]
    change env5 x p A + x (i+1)=mult (x (i+2)) (B i)+_+_ at u
    exact S.via y (by omega)
  have eq := S.hitBlock (t.atom _) (t.atom _) (fun a =>
    (by decide : ∀ i : Ix5, i+1≠i+2) i (t.inj _ _ a)) (S.wBlocks t (r.eq i)).2 next e
  have s := r.eq i
  unfold WRow at s
  have src := S.wheelSource t mid e (i:=i) (by omega) (S.mult_mem (t.atom (i+1)).1 (A i))
    (posMult (t.atom _).2.1 (r.left _))
  have a := src.2.resolve_right src.1
  apply Classical.byContradiction
  intro ne
  change env5 x p A + x (i+1)=mult (x (i+2)) (B i)+_+_ at u
  exact S.excludes e.1.1 (S.envPF t hp mid r m).1 ne (S.via (k (i+1)) (by omega))

theorem minusArrows (t : S.Wheel x p) (r : WheelRows x p A B) (m : WMinus x p) (i)
    (z : 0<excess5 A B (i+3)) (h : Int) (hh : S.Atom h)
    (ne : h≠x i) (d : h≠x (i+2)) : S.Uses (env5 x p A+h) (x i) := by
  obtain ⟨j,e⟩ := t.all h hh
  subst h
  have q := S.usesPow (t.atom (i+3+2)) z
  change S.Uses (rem5 x A B (i+3)) (x (i+3+2)) at q
  rw [(by decide : ∀ i : Ix5, i+3+2=i) i] at q
  have k (j) : S.mem (rem5 x A B j) := S.mult_mem (t.atom _).1 _
  have b (j) : S.mem (right5 x B j) := S.mult_mem (t.atom _).1 _
  have choices := (by decide : ∀ i j : Ix5, j=i ∨ j=i+1 ∨ j=i+2 ∨ j=i+3 ∨ j=i+4) i j
  rw [envRow r m j]
  rcases choices with e|e|e|e|e <;> subst j
  · exact (ne rfl).elim
  · rw [(by decide : ∀ i : Ix5, i+1+2=i+3) i]
    exact S.via (S.add (S.add (b (i+1+4)) (k (i+1))) q) (by omega)
  · exact (d rfl).elim
  · exact S.via (S.add (S.add (b (i+3+4)) q) (k (i+3+2))) (by omega)
  · have u := S.usesPow (t.atom (i+4+4+2)) (r.right (i+4+4))
    change S.Uses (right5 x B (i+4+4)) (x (i+4+4+2)) at u
    rw [(by decide : ∀ i : Ix5, i+4+4+2=i) i] at u
    exact S.via (S.add (S.add u (k (i+4))) (k (i+4+2))) (by omega)

theorem minusHigh (t : S.Wheel x p) (hp : S.P p) (mid : S.Mid p) (asym : S.AS)
    (r : WheelRows x p A B) (m : WMinus x p) (i)
    (z : 0<excess5 A B (i+3)) (e : S.Entry v h (x (i+2))) : v=S.F-env5 x p A := by
  have eq : env5 x p A+(S.F-env5 x p A)=S.F := by omega
  have he := S.envPF t hp mid r m
  have hq := S.reflect asym he
  have u : S.Entry (S.F-env5 x p A) (x i) (x (i+2)) := by
    refine ⟨hq,t.atom _,?_⟩
    intro y hy w
    have f : y≠x i := fun a => hq.1.1 (S.via w (by omega))
    exact Classical.byContradiction (fun d => S.opposite eq (S.minusArrows t r m i z y hy f d) w)
  have same := S.sameColumn (t.atom _) e u
  by_cases a : h=x i
  · omega
  have b : h≠x (i+2) := fun c => e.1.1.1 (S.via (S.atSingle e.1.1 e.2.1 e.2.2) (by omega))
  have w := S.minusArrows t r m i z h e.2.1 a b
  exact (S.excludes e.1.1 S.lastPF e.1.2 (S.via w (by omega))).elim

theorem minusPure (t : S.Wheel x p) (hp : S.P p) (mid : S.Mid p) (asym : S.AS)
    (r : WheelRows x p A B) (m : WMinus x p) {y} (hy : S.Atom y)
    (e : S.Entry v h y) : v=env5 x p A ∨ v=S.F-env5 x p A := by
  obtain ⟨j,a⟩ := t.all y hy
  have w : x (j+3+2)=y := by rw [(by decide : ∀ j : Ix5, j+3+2=j) j,a]
  rw [← w] at e
  by_cases z : excess5 A B (j+3+3)=0
  · exact .inl (S.minusZero t hp mid r m _ z e)
  · exact .inr (S.minusHigh t hp mid asym r m _ (by omega) e)
end P20.NS
