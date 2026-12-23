module

public import P20.MissingColour.WheelEntry

@[expose] public section

namespace P20.NS
variable (S : NS) {p v : Int} {x : Ix5 → Int} {A B Z : Ix5 → Nat}
def sum5 (w : Ix5 → Int) := w 0+w 1+w 2+w 3+w 4
def pow5 (x : Ix5 → Int) (z : Ix5 → Nat) := fun i => mult (x i) (z i)
def left5 (x : Ix5 → Int) (a : Ix5 → Nat) := fun i => mult (x (i+1)) (a i)
def right5 (x : Ix5 → Int) (b : Ix5 → Nat) := fun i => mult (x (i+2)) (b i)
def excess5 (a b : Ix5 → Nat) (i : Ix5) := b i-(a (i+1)+1)
def rem5 (x : Ix5 → Int) (a b : Ix5 → Nat) := right5 x (excess5 a b)
def env5 (x : Ix5 → Int) (p : Int) (a : Ix5 → Nat) := 3*p-sum5 (left5 x a)

theorem fiveCases : ∀ i : Ix5, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide

theorem wheelFrame (t : S.Wheel x p) : S.Frame (x 0) (x 1) (x 2) (x 3) (x 4) := by
  refine ⟨t.atom _,t.atom _,t.atom _,t.atom _,t.atom _,?_,?_⟩
  · intro z hz
    obtain ⟨i,e⟩ := t.all z hz
    rcases fiveCases i with h|h|h|h|h <;> subst i <;> grind
  · have d (i j) (h : i≠j) : x i≠x j := fun e => h (t.inj _ _ e)
    simp
    repeat first | constructor | exact d _ _ (by decide)

theorem wheelFactor (t : S.Wheel x p) (m : S.mem v) : ∃ z, v=sum5 (pow5 x z) := by
  obtain ⟨a,b,c,d,e,h⟩ := S.factor5 (S.wheelFrame t) m
  exact ⟨fun i => [a,b,c,d,e].get i,h⟩

theorem sum5Mem {w : Ix5 → Int} (m : ∀ i, S.mem (w i)) : S.mem (sum5 w) :=
  S.add (S.add (S.add (S.add (m 0) (m 1)) (m 2)) (m 3)) (m 4)

theorem sum5Sub (w u : Ix5 → Int) : sum5 (fun i => w i-u i)=sum5 w-sum5 u := by
  simp only [sum5]; omega

theorem sum5At (w : Ix5 → Int) (i) : sum5 w=w i+w (i+1)+w (i+2)+w (i+3)+w (i+4) := by
  rcases fiveCases i with h|h|h|h|h <;> subst i <;>
    simp only [sum5,show (0:Ix5)+1=1 from rfl,show (0:Ix5)+2=2 from rfl,
    show (0:Ix5)+3=3 from rfl,show (0:Ix5)+4=4 from rfl,
    show (1:Ix5)+1=2 from rfl,show (1:Ix5)+2=3 from rfl,
    show (1:Ix5)+3=4 from rfl,show (1:Ix5)+4=0 from rfl,
    show (2:Ix5)+1=3 from rfl,show (2:Ix5)+2=4 from rfl,
    show (2:Ix5)+3=0 from rfl,show (2:Ix5)+4=1 from rfl,
    show (3:Ix5)+1=4 from rfl,show (3:Ix5)+2=0 from rfl,
    show (3:Ix5)+3=1 from rfl,show (3:Ix5)+4=2 from rfl,
    show (4:Ix5)+1=0 from rfl,show (4:Ix5)+2=1 from rfl,
    show (4:Ix5)+3=2 from rfl,show (4:Ix5)+4=3 from rfl] <;> omega

theorem envGap (t : S.Wheel x p) (mid : S.Mid p) (r : WheelRows x p A B) :
    ¬ S.mem (env5 x p A) := by
  intro m
  obtain ⟨z,w⟩ := S.wheelFactor t m
  unfold env5 at w
  unfold Mid at mid
  have h (i) : p+x i=left5 x A i+right5 x B i := r.eq i
  by_cases high : ∃ i, B i≤A (i+1)+z (i+2)
  · obtain ⟨i,e⟩ := high
    have d := S.diffMult (t.atom (i+2)).1 e
    rw [mult_split,← (show left5 x A (i+1)=mult (x (i+2)) (A (i+1)) by
      unfold left5; rw [(by decide : ∀ i : Ix5, i+1+1=i+2) i])] at d
    change S.mem (left5 x A (i+1)+pow5 x z (i+2)-right5 x B i) at d
    have l (j) : S.mem (left5 x A j) := S.mult_mem (t.atom _).1 _
    have f (j) : S.mem (pow5 x z j) := S.mult_mem (t.atom _).1 _
    have s := S.add (S.add (l (i+2)) (S.add (l (i+3)) (l (i+4))))
      (S.add (S.add (f i) (f (i+1))) (S.add (f (i+3)) (f (i+4))))
    rw [sum5At _ i,sum5At (pow5 x z) i] at w
    have := h i
    exact S.gap (S.via (S.add d (S.add s (t.atom i).1)) (by omega))
  · have all (i) : S.mem (right5 x B i-x (i+2)-pow5 x z (i+2)) := by
      have le : z (i+2)<B i := Nat.lt_of_not_ge (fun e => high ⟨i,by omega⟩)
      exact S.via (S.usesDiff (t.atom (i+2)) le) (by unfold right5 pow5; omega)
    have z0 := S.sum5Mem all
    rw [sum5Sub,sum5Sub] at z0
    have e (v : Ix5 → Int) : sum5 (fun i => v (i+2))=sum5 v := by
      rw [sum5At v 2]
      change v 2+v 3+v 4+v 0+v 1=v 2+v 3+v 4+v 0+v 1
      rfl
    rw [e,e] at z0
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    unfold sum5 at w z0
    exact S.gap (S.via z0 (by omega))

theorem excessValue (r : WheelRows x p A B) (m : WMinus x p) (i) :
    right5 x B i=left5 x A (i+1)+x (i+2)+rem5 x A B i := by
  have z := m i _ _ _ _ (r.eq i) (r.eq (i+1))
  have e : B i=A (i+1)+1+excess5 A B i := by unfold excess5; omega
  unfold rem5 right5 left5
  rw [(by decide : ∀ i : Ix5, i+1+1=i+2) i,e,mult_split,nextMult]

theorem envRow (r : WheelRows x p A B) (m : WMinus x p) (i) :
    env5 x p A+x i=right5 x B (i+4)+rem5 x A B i+rem5 x A B (i+2) := by
  have h (j) : p+x j=left5 x A j+right5 x B j := r.eq j
  have a := h i
  have b := h (i+2)
  have c := h (i+4)
  have u := excessValue r m i
  have v := excessValue r m (i+2)
  rw [(by decide : ∀ i : Ix5, i+2+1=i+3) i,(by decide : ∀ i : Ix5, i+2+2=i+4) i] at v
  unfold env5
  rw [sum5At _ i]
  omega
end P20.NS
