module

public import P20.MissingColour.Collapse

@[expose] public section

namespace P20.NS
variable (S : NS) {p : Int} {x : Ix5 → Int}
structure Wheel (x : Ix5 → Int) (p : Int) : Prop where
  atom : ∀ i, S.Atom (x i)
  inj : ∀ i j, x i=x j → i=j
  all : ∀ z, S.Atom z → ∃ i, x i=z
  row : ∀ i, S.Both (x (i+1)) (x (i+2)) (p+x i)

def WRow (x : Ix5 → Int) (p : Int) (i : Ix5) (a b : Nat) :=
  p+x i=mult (x (i+1)) a+mult (x (i+2)) b

theorem wheelOfCycle (t : S.CyclicMid p) : ∃ x, S.Wheel x p := by
  obtain ⟨a,b,c,d,e,f,A,B,C,D,E⟩ := t
  let x : Ix5 → Int := fun i => [a,b,c,d,e].get i
  have cases5 : ∀ i : Ix5, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
  refine ⟨x,?_,?_,?_,?_⟩
  · intro i
    rcases cases5 i with h|h|h|h|h <;> subst i
    · exact f.ha
    · exact f.hx
    · exact f.hi
    · exact f.hj
    · exact f.hk
  · intro i j h
    have nd := f.nd
    simp at nd
    rcases cases5 i with r|r|r|r|r <;> subst i <;>
      rcases cases5 j with s|s|s|s|s <;> subst j <;>
      first | rfl | (simp only [show x 0=a from rfl,show x 1=b from rfl,show x 2=c from rfl,
        show x 3=d from rfl,show x 4=e from rfl] at h; grind)
  · intro z hz
    rcases f.gen _ hz with h|h|h|h|h
    · exact ⟨2,h.symm⟩
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨3,h.symm⟩
    · exact ⟨4,h.symm⟩
  · intro i
    rcases cases5 i with r|r|r|r|r <;> subst i
    · exact A
    · exact B
    · exact C
    · intro z hz
      change S.Uses (p+d) z ↔ z∈[e,a]
      rw [D _ hz]; simp [or_comm]
    · exact E

theorem wheelForbid (t : S.Wheel x p) (i z : Ix5)
    (h : z≠i+1) (k : z≠i+2) : ¬ S.Uses (p+x i) (x z) := by
  intro w
  have e := (t.row i _ (t.atom z)).mp w
  simp at e
  exact e.elim (fun a => h (t.inj _ _ a)) (fun a => k (t.inj _ _ a))

theorem wChoose (t : S.Wheel x p) (i) :
    ∃ a b c d, WRow x p i a b ∧ WRow x p i c d ∧ 0<b ∧ 0<c := by
  obtain ⟨a,b,c,d,h,k,r,s,_⟩ := S.pickBoth (t.atom _) (t.atom _) (t.row i)
  exact ⟨a,b,c,d,r,s,h,k⟩

theorem wProp (t : S.Wheel x p) (i : Ix5) {a b c d e f}
    (r : WRow x p i a b) (s : WRow x p (i+1) c d)
    (u : WRow x p (i+4) e f) (h : b≤c) : f≤a := by
  unfold WRow at *
  rw [(by decide : ∀ i : Ix5, i+1+1=i+2) i,(by decide : ∀ i : Ix5, i+1+2=i+3) i] at s
  rw [(by decide : ∀ i : Ix5, i+4+1=i) i,(by decide : ∀ i : Ix5, i+4+2=i+1) i] at u
  apply Nat.le_of_not_lt
  intro l
  have w := S.add (S.usesDiff (t.atom (i+1)) l) (S.mult_mem (t.atom i).1 e)
  have v := S.add w (t.atom i).1
  have no := S.wheelForbid t (i+4) (i+3) ((by decide : ∀ i : Ix5, i+3≠i+4+1) i)
    ((by decide : ∀ i : Ix5, i+3≠i+4+2) i)
  by_cases z : d=0
  · rw [z,zeroMult] at s
    by_cases y : b=c
    · have m := t.atom i
      have neq : x i≠x (i+1) := fun w => (by decide : ∀ i : Ix5, i≠i+1) i (t.inj _ _ w)
      subst c
      have := (t.atom (i+1)).2.1
      have := m.2.2 _ _ (t.atom (i+1)).1 (S.mult_mem (t.atom (i+1)).1 a) (by omega)
      omega
    apply S.wheelForbid t (i+4) (i+2) ((by decide : ∀ i : Ix5, i+2≠i+4+1) i)
      ((by decide : ∀ i : Ix5, i+2≠i+4+2) i)
    exact S.via (S.add v (S.usesDiff (t.atom (i+2)) (show b<c by omega))) (by omega)
  · apply no
    exact S.via (S.add v (S.add (S.diffMult (t.atom (i+2)).1 h)
      (S.usesPow (t.atom (i+3)) (show 0<d by omega)))) (by omega)

def WPlusAt (x : Ix5 → Int) (p : Int) (i : Ix5) :=
  ∀ a b c d, WRow x p i a b → WRow x p (i+1) c d → b≤c

def WPlus (x : Ix5 → Int) (p : Int) := ∀ i, WPlusAt x p i
def WMinus (x : Ix5 → Int) (p : Int) := ∀ i a b c d, WRow x p i a b →
  WRow x p (i+1) c d → c<b

theorem wTwo (t : S.Wheel x p) (i : Ix5) {a b c d}
    (r : WRow x p i a b) (s : WRow x p (i+1) c d) (h : b≤c) :
    WPlusAt x p (i+3) := by
  intro e f j k u v
  rw [(by decide : ∀ i : Ix5, i+3+1=i+4) i] at v
  have m := S.wProp t i r s v h
  refine S.wProp t (i+4) (d:=b) (e:=e) v ?_ ?_ m
  · rw [(by decide : ∀ i : Ix5, i+4+1=i) i]; exact r
  · rw [(by decide : ∀ i : Ix5, i+4+4=i+3) i]; exact u

theorem wSigns (t : S.Wheel x p) : WPlus x p ∨ WMinus x p := by
  by_cases n : WMinus x p
  · exact .inr n
  left
  have step (i) (h : WPlusAt x p i) : WPlusAt x p (i+3) := by
    obtain ⟨a,b,_,_,r,_⟩ := S.wChoose t i
    obtain ⟨c,d,_,_,s,_⟩ := S.wChoose t (i+1)
    exact S.wTwo t i r s (h _ _ _ _ r s)
  have ex : ∃ i, WPlusAt x p i := by
    apply Classical.byContradiction
    intro u
    apply n
    intro i a b c d r s
    exact Nat.lt_of_not_ge (fun e => u ⟨_,S.wTwo t i r s e⟩)
  obtain ⟨i,h⟩ := ex
  have a := step i h
  have b := step _ a
  have c := step _ b
  have d := step _ c
  intro j
  have v := (by decide : ∀ i j : Ix5, j=i ∨ j=i+3 ∨ j=i+3+3 ∨ j=i+3+3+3 ∨ j=i+3+3+3+3) i j
  rcases v with e|e|e|e|e <;> subst j
  · exact h
  · exact a
  · exact b
  · exact c
  · exact d
end P20.NS
