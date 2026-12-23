module

public import P20.Rectangle.Shapes.Pair108

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c : Int} {k l i j I J d e R V : Nat}

def Touch108 (a x y : Int) (i j : Nat) := S.mem (mult x i+mult y j-a)
def Tip108 (a x y : Int) (i j : Nat) := S.Touch108 a x y i j ∧
  ∀ u v, u≤i → v≤j → S.Touch108 a x y u v → u=i ∧ v=j

theorem minTouch108 (h : S.Touch108 a x y I J) :
    ∃ i j, i≤I ∧ j≤J ∧ S.Tip108 a x y i j := by
  obtain ⟨i,u,b⟩ := least (fun z => ∃ v, v≤J ∧ S.Touch108 a x y z v) I ⟨J,by omega,h⟩
  have d : i≤I := Nat.le_of_not_lt (fun z => b I z ⟨J,by omega,h⟩)
  obtain ⟨v,q,w⟩ := u
  obtain ⟨j,r,l⟩ := least (S.Touch108 a x y i) v w
  have m : j≤v := Nat.le_of_not_lt (fun z => l v z w)
  refine ⟨i,j,d,by omega,r,?_⟩
  intro x' y' h1 h2 h3
  have e : x'=i := by
    by_cases e : x'=i
    · exact e
    exact (b x' (by omega) ⟨y',by omega,h3⟩).elim
  subst x'
  exact ⟨rfl,Nat.le_antisymm h2 (Nat.le_of_not_lt (fun z => l _ z h3))⟩

theorem tipWord108 (t : S.Rect108 a b x y c k l) (h : S.Tip108 a x y i j)
    (u : i≤k) (v : j≤l) : ∃ r w, Point108 a x y i j r w c := by
  have nd := t.nd
  simp at nd
  have hi : 0<i := by
    by_cases e : i=0
    · have m := h.1
      simp only [Touch108,e,zeroMult,Int.zero_add] at m
      have := S.shortSingle t.ycrit (show j<l+1 by omega) _ t.ha m
      omega
    omega
  have hj : 0<j := by
    by_cases e : j=0
    · have m := h.1
      simp only [Touch108,e,zeroMult,Int.add_zero] at m
      have := S.shortSingle t.xcrit (show i<k+1 by omega) _ t.ha m
      omega
    omega
  have no : ¬ S.Uses (mult x i+mult y j-a) b := by
    intro z
    have := t.eq
    unfold Uses at z
    exact S.gap (S.via (S.add z (S.add (S.diffMult t.hi.1 u) (S.diffMult t.hj.1 v))) (by omega))
  have nx : ¬ S.Uses (mult x i+mult y j-a) x := by
    intro z
    unfold Uses at z
    have := predMult x hi
    have := h.2 (i-1) j (by omega) (by omega) (S.via z (by omega))
    omega
  have ny : ¬ S.Uses (mult x i+mult y j-a) y := by
    intro z
    unfold Uses at z
    have := predMult y hj
    have := h.2 i (j-1) (by omega) (by omega) (S.via z (by omega))
    omega
  obtain ⟨r,w,z⟩ := S.extractak_ t.toFrame h.1 no nx ny
  refine ⟨r,w,?_⟩
  simp only [word5,zeroMult] at z
  unfold Point108
  rw [nextMult a]
  omega

theorem touchBound108 (t : S.Rect108 a b x y c k l) (h : S.Touch108 a x y i j)
    (u : i≤k) (z : S.End108 a x y d) (p : i<d) : 1<j := by
  by_cases r : j=0
  · simp only [Touch108,r,zeroMult,Int.add_zero] at h
    have := S.shortSingle t.xcrit (show i<k+1 by omega) _ t.ha h
    have nd := t.nd
    simp at nd
    omega
  by_cases r' : j=1
  · exact (z.2 i p (by simpa [Touch108,r'] using h)).elim
  omega

theorem second108 (t : S.Stair108 a b x y c k l d e R V)
    (h : S.P (mult y (l-1)+x-a)) (g : e=l) (u : 2<d) :
    ∃ j r w, 1<j ∧ j<e ∧ Point108 a x y 2 j r w c := by
  have k0 := t.kl
  have l0 := t.ll
  have m : S.Touch108 a x y 2 (l-1) := by
    unfold Touch108
    simp only [show (2:Nat)=1+1 by decide,nextMult,zeroMult]
    exact S.via (h.1.2 _ t.hi.1 t.hi.2.1) (by omega)
  obtain ⟨i,j,b,c',w⟩ := S.minTouch108 m
  have j0 := S.touchBound108 t.toRect108 w.1 (by omega) t.dx (by omega)
  have j1 : S.Touch108 a y x j i := by unfold Touch108;rw [Int.add_comm];exact w.1
  have i0 := S.touchBound108 (S.flipAxis108 t.toRect108) j1 (by omega) t.ey (by omega)
  obtain ⟨r,v,z⟩ := S.tipWord108 t.toRect108 w (by omega) (by omega)
  exact ⟨j,r,v,j0,by omega,by rw [show 2=i by omega];exact z⟩
end P20.NS
