module

public import P20.Rectangle.Shapes.Gate108

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c : Int} {k l i j d e r v : Nat}
def End108 (a x y : Int) (d : Nat) := First (fun i => S.mem (mult x i+y-a)) d

theorem endpoint108 (t : S.Rect108 a b x y c k l) : ∃ d, S.End108 a x y d :=
  least _ k (S.via (t.xa.1.2 _ t.hj.1 t.hj.2.1) (by omega : mult x k-a+y=mult x k+y-a))

theorem endRange108 (t : S.Rect108 a b x y c k l) (u : S.End108 a x y d) :
    1≤d ∧ d≤k := by
  constructor
  · by_cases h : d=0
    · subst d
      have w := u.1
      simp only [zeroMult,Int.zero_add] at w
      have := S.atomOnly t.hj _ t.ha w
      have nd := t.nd
      simp at nd
      omega
    omega
  · exact Nat.le_of_not_lt (fun z => u.2 k z
      (S.via (t.xa.1.2 _ t.hj.1 t.hj.2.1) (by omega)))

theorem endWord108 (t : S.Rect108 a b x y c k l) (u : S.End108 a x y d) :
    ∃ r v, Point108 a x y d 1 r v c := by
  obtain ⟨p,h⟩ := S.endRange108 t u
  have nb : ¬ S.Uses (mult x d+y-a) b := by
    intro w
    have q := S.diffMult t.hi.1 h
    have e := S.diffMult t.hj.1 (show 1≤l by have := t.ll;omega)
    simp only [nextMult,zeroMult,Int.zero_add] at e
    have := t.eq
    unfold Uses at w
    exact S.gap (S.via (S.add w (S.add q e)) (by omega))
  have nx : ¬ S.Uses (mult x d+y-a) x := by
    intro w
    have := predMult x p
    unfold Uses at w
    exact u.2 (d-1) (by omega) (S.via w (by omega))
  have ny : ¬ S.Uses (mult x d+y-a) y := by
    intro w
    unfold Uses at w
    have e := S.shortSingle t.xcrit (show d<k+1 by omega) _ t.ha
      (S.via w (by omega))
    have nd := t.nd
    simp at nd
    omega
  obtain ⟨r,v,z⟩ := S.extractak_ t.toFrame u.1 nb nx ny
  refine ⟨r,v,?_⟩
  simp only [word5,zeroMult] at z
  simp only [Point108,nextMult,zeroMult]
  omega

theorem endOne108 (t : S.Rect108 a b x y c k l) (u : S.End108 a x y d) :
    d=1 ↔ S.Uses (x+y) a := by
  constructor
  · intro h
    subst d
    simpa [Uses] using u.1
  intro h
  have := S.endRange108 t u
  have z : ¬1<d := fun w => u.2 1 w (by simpa [Uses] using h)
  omega

theorem diagonal108 (t : S.Rect108 a b x y c k l)
    (u : S.End108 a x y d) (w : S.End108 b y x e) : d=k ∨ e=l := by
  have := S.endRange108 t u
  have := S.endRange108 (S.flipAxis108 (S.flipRow108 t)) w
  apply Classical.byContradiction
  intro no
  exact S.rectAvoid108 t (i:=d) (j:=1) (r:=1) (v:=e) (by simpa using u.1)
    (by simpa [Int.add_comm] using w.1) (by omega) (by omega)

theorem cornerPF108 (asym : S.AS) (t : S.Rect108 a b x y c k l)
    (u : S.End108 a x y d) (w : S.End108 b y x e) :
    d=k ∧ e=l ↔ S.P (mult x (k-1)+y-a) ∧ S.P (mult y (l-1)+x-b) := by
  have := t.kl
  have := t.ll
  constructor
  · rintro ⟨rfl,rfl⟩
    have h := S.rectPair108 asym t (i:=d-1) (j:=1) (r:=1) (v:=e-1)
      (by omega) (by omega)
    simp only [nextMult,zeroMult,Int.zero_add,Int.add_comm x (mult y (e-1))] at h
    exact (h.resolve_left (u.2 _ (by omega))).resolve_left (w.2 _ (by omega))
  rintro ⟨p,q⟩
  have back {a x y : Int} {k d : Nat} (hx : S.Atom x) (p : S.P (mult x (k-1)+y-a))
      (u : S.End108 a x y d) (le : d≤k) : d=k := by
    by_cases h : d=k
    · exact h
    exact (p.1.1 (S.via (S.add u.1 (S.diffMult hx.1 (show d≤k-1 by omega))) (by omega))).elim
  exact ⟨back t.hi p u (S.endRange108 t u).2,back t.hj q w
    (S.endRange108 (S.flipAxis108 (S.flipRow108 t)) w).2⟩
end P20.NS
