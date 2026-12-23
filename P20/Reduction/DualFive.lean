module

public import P20.Reduction.MixedFive

@[expose] public section

namespace P20.NS
variable (S : NS) {p q : Int} {x y : Ix5 → Int} {l r u v : Ix5 → Nat}

def StepTwo (x y : Ix5 → Int) := ∀ i, y i=x (2*i)
def revFive (x : Ix5 → Int) (i : Ix5) := x (4*i)

theorem stepRev (h : StepTwo x y) : StepTwo y (revFive x) := by
  intro i
  rw [h,revFive,(by decide : ∀ i : Ix5, 2*(2*i)=4*i) i]

def revFiveNat (r : Ix5 → Nat) (i : Ix5) := r (4*i)

theorem flipChoice (w : ChosenFive x p l r) :
    ChosenFive (revFive x) p (revFiveNat r) (revFiveNat l) := by
  refine ⟨?_,fun i => w.rp _,fun i => w.lp _⟩
  intro i
  unfold revFive revFiveNat
  rw [(by decide : ∀ i : Ix5, 4*(i+4)=4*i+1) i,
      (by decide : ∀ i : Ix5, 4*(i+1)=4*i+4) i,Int.add_comm (mult _ _) _]
  exact w.row _

theorem flipRing (t : S.RingFive x p) : S.RingFive (revFive x) p := by
  refine ⟨fun i => t.atom _,?_,?_⟩
  · intro i j e
    exact (by decide : ∀ i j : Ix5, 4*i=4*j → i=j) i j (t.distinct _ _ e)
  intro i z hz
  unfold revFive
  rw [(by decide : ∀ i : Ix5, 4*(i+4)=4*i+1) i,
      (by decide : ∀ i : Ix5, 4*(i+1)=4*i+4) i,t.rows _ _ hz]
  simp [or_comm]

theorem flipSign (w : Back5 l r) : Forward5 (revFiveNat r) (revFiveNat l) := by
  intro i
  unfold revFiveNat
  have h := w (4*(i+2))
  rw [(by decide : ∀ i : Ix5, 4*(i+2)+2=4*i) i] at h
  exact h

theorem separateFive (t : S.RingFive x p) (d : StepTwo x y)
    (a : ChosenFive x p l r) (b : ChosenFive y q u v)
    (f : Forward5 l r) (e : p+q=S.F) : v 2+l 2<r 0 := by
  apply Nat.lt_of_not_ge
  intro h
  have e0 : p+x 0=mult (x 4) (l 0)+mult (x 1) (r 0) := a.row 0
  have e2 : p+x 2=mult (x 1) (l 2)+mult (x 3) (r 2) := a.row 2
  have e3 : p+x 3=mult (x 2) (l 3)+mult (x 4) (r 3) := a.row 3
  have z : q+y 2=mult (y 1) (u 2)+mult (y 3) (v 2) := b.row 2
  rw [show y 2=x 4 from d 2,show y 1=x 2 from d 1,show y 3=x 1 from d 3] at z
  have k : l 0<r 3 := f 3
  have m := S.diffMult (t.atom 1).1 h
  rw [mult_split] at m
  have s := S.add (S.usesDiff (t.atom 4) k) (S.usesPow (t.atom 3) (a.rp 2))
  have w := S.add (S.usesPow (t.atom 2) (b.lp 2)) (S.mult_mem (t.atom 2).1 (l 3))
  exact S.gap (S.via (S.add (S.add m s) (S.add w (t.atom 0).1)) (by omega))

theorem dualForward (t : S.RingFive x p) (d : StepTwo x y)
    (a : ChosenFive x p l r) (b : ChosenFive y q u v)
    (f : Forward5 l r) (g : Forward5 u v) (e : p+q=S.F) : False := by
  have h := S.separateFive t d a b f e
  have e0 : p+x 0=mult (x 4) (l 0)+mult (x 1) (r 0) := a.row 0
  have z : q+y 2=mult (y 1) (u 2)+mult (y 3) (v 2) := b.row 2
  have w : q+y 0=mult (y 4) (u 0)+mult (y 1) (v 0) := b.row 0
  have j : q+y 4=mult (y 3) (u 4)+mult (y 0) (v 4) := b.row 4
  rw [show y 2=x 4 from d 2,show y 1=x 2 from d 1,show y 3=x 1 from d 3] at z
  rw [show y 0=x 0 from d 0,show y 4=x 3 from d 4,show y 1=x 2 from d 1] at w
  rw [show y 4=x 3 from d 4,show y 3=x 1 from d 3,show y 0=x 0 from d 0] at j
  have gg : u 1<v 4 := g 4
  have two : 2≤v 4 := by have := b.lp 1; omega
  have m := S.diffMult (t.atom 0).1 two
  change S.mem (mult (x 0) (v 4)-(0+x 0+x 0)) at m
  have n := S.diffMult (t.atom 1).1 (show v 2≤r 0 by omega)
  have o := S.diffMult (t.atom 2).1 (Nat.le_of_lt (show u 2<v 0 from g 0))
  have s := S.usesPow (t.atom 3) (b.lp 0)
  have k := S.add (S.mult_mem (t.atom 4).1 (l 0)) (t.atom 4).1
  have i := S.mult_mem (t.atom 1).1 (u 4)
  exact S.gap (S.via (S.add (S.add m n) (S.add (S.add o s) (S.add k i))) (by omega))

theorem dualFive (t : S.RingFive x p) (s : S.RingFive y q)
    (d : StepTwo x y) (e : p+q=S.F) : False := by
  obtain ⟨l,r,a⟩ := S.mixedFive t
  obtain ⟨u,v,b⟩ := S.mixedFive s
  rcases S.signRight t a.row a.rp with f|f <;>
    rcases S.signRight s b.row b.rp with g|g
  · exact S.dualForward t d a b f g e
  · exact S.dualForward (S.flipRing s) (stepRev (stepRev (stepRev d)))
      (flipChoice b) (flipChoice (flipChoice a)) (flipSign g)
      (by
        intro i
        unfold revFiveNat
        rw [(by decide : ∀ i : Ix5, 4*(4*(i+2))=i+2) i,
            (by decide : ∀ i : Ix5, 4*(4*i)=i) i]
        exact f i) (by omega)
  · exact S.dualForward s (stepRev d) b (flipChoice a) g (flipSign f) (by omega)
  · exact S.dualForward (S.flipRing t) (stepRev (stepRev d))
      (flipChoice a) (flipChoice b) (flipSign f) (flipSign g) e
end P20.NS
