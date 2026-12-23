module

public import P20.Rectangle.Shapes.Shape108

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c : Int} {k l d e R V i j I J : Nat}

structure Step108 (a x y : Int) (e i j : Nat) : Prop where
  tip : S.Tip108 a x y i j
  down : j<e
  first : ∀ u v, v<e → S.Touch108 a x y u v → i≤u

theorem swapTouch108 (h : S.Touch108 a x y i j) : S.Touch108 a y x j i := by
  unfold Touch108;rw [Int.add_comm];exact h

theorem makeStep108 (h : S.Touch108 a x y I J) (v : J<e) :
    ∃ i j, S.Step108 a x y e i j ∧ i≤I := by
  obtain ⟨i,q,b⟩ := least (fun z => ∃ r, r<e ∧ S.Touch108 a x y z r) I ⟨J,v,h⟩
  have low (u w) (s : w<e) (t : S.Touch108 a x y u w) : i≤u :=
    Nat.le_of_not_lt (fun r => b _ r ⟨w,s,t⟩)
  obtain ⟨w,p,t⟩ := q
  obtain ⟨u,j,hu,hj,f⟩ := S.minTouch108 t
  have := low u j (by omega) f.1
  have eq : u=i := by omega
  subst u
  exact ⟨i,j,⟨f,by omega,low⟩,low I J v h⟩

theorem advance108 (t : S.Stair108 a b x y c k l d e R V)
    (z : S.Step108 a x y e i j) (h : 1<j) :
    ∃ I J, S.Step108 a x y j I J ∧ i<I ∧ I≤d ∧ 1≤J := by
  obtain ⟨u,v,w,b⟩ := S.makeStep108 (I:=d) (J:=1) (by simpa [Touch108] using t.dx.1) h
  have le := (S.endRange108 t.toRect108 t.dx).2
  have e0 := z.down
  have r := w.down
  have p := z.first u v (by omega) w.tip.1
  have ne : i<u := by
    by_cases q : u≤i
    · have := z.tip.2 u v q (by omega) w.tip.1
      omega
    omega
  have pos : 1≤v := by
    by_cases q : v=0
    · have g := w.tip.1
      simp only [Touch108,q,zeroMult,Int.add_zero] at g
      have := S.shortSingle t.xcrit (show u<k+1 by omega) _ t.ha g
      have nd := t.nd
      simp at nd;omega
    omega
  exact ⟨u,v,w,ne,b,pos⟩

theorem middle108 (t : S.Stair108 a b x y c k l d e R V)
    (h : ¬ S.Flat108 a x y d e) :
    ∃ i j, S.Step108 a x y e i j ∧ 1<i ∧ i<d ∧ 1<j := by
  have p := t.wide
  have q := t.tall
  obtain ⟨i,j,w,b⟩ := S.makeStep108 (e:=e) (I:=d-1) (J:=e-1)
    (Classical.byContradiction h) (by omega)
  have hd := (S.endRange108 t.toRect108 t.dx).2
  have he := (S.endRange108 (S.flipAxis108 t.toRect108) t.ey).2
  have j0 := w.down
  have j1 := S.touchBound108 t.toRect108 w.tip.1 (by omega) t.dx (by omega)
  have i1 := S.touchBound108 (S.flipAxis108 t.toRect108) (S.swapTouch108 w.tip.1)
    (by omega) t.ey j0
  exact ⟨i,j,w,i1,by omega,j1⟩

theorem turn108 (asym : S.AS) (t : S.Rect108 a b x y c k l)
    (p : i+I=k) (q : j+J=l) (no : ¬ S.Touch108 a x y i j) :
    S.Touch108 b x y I J ∨
    (S.P (mult x i+mult y j-a) ∧ S.P (mult x I+mult y J-b) ∧
      S.Touch108 b x y (I+1) J ∧ S.Touch108 b x y I (J+1) ∧
      S.Touch108 a x y (i+1) j ∧ S.Touch108 a x y i (j+1)) := by
  rcases S.rectPair108 asym t p q with h|h|⟨h,w⟩
  · exact (no h).elim
  · exact .inl h
  refine .inr ⟨h,w,?_,?_,?_,?_⟩ <;> unfold Touch108 <;> rw [nextMult]
  · exact S.via (w.1.2 _ t.hi.1 t.hi.2.1) (by omega)
  · exact S.via (w.1.2 _ t.hj.1 t.hj.2.1) (by omega)
  · exact S.via (h.1.2 _ t.hi.1 t.hi.2.1) (by omega)
  · exact S.via (h.1.2 _ t.hj.1 t.hj.2.1) (by omega)
end P20.NS
