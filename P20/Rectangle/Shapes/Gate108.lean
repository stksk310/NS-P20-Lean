module

public import P20.Rectangle.Shapes.Cross108

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c : Int} {k l i j r v : Nat}

theorem flipRow108 (t : S.Rect108 a b x y c k l) : S.Rect108 b a x y c k l := by
  have nd := t.nd
  simp at nd
  exact ⟨⟨t.hx,t.ha,t.hi,t.hj,t.hk,fun z hz => by have := t.gen z hz;omega,
    by simp;omega⟩,t.xcrit,t.ycrit,t.kl,t.ll,t.xb,t.xa,t.yb,t.ya,by have := t.eq;omega,t.ne⟩

theorem flipAxis108 (t : S.Rect108 a b x y c k l) : S.Rect108 a b y x c l k := by
  have nd := t.nd
  simp at nd
  exact ⟨⟨t.ha,t.hx,t.hj,t.hi,t.hk,fun z hz => by have := t.gen z hz;omega,
    by simp;omega⟩,t.ycrit,t.xcrit,t.ll,t.kl,t.ya,t.yb,t.xa,t.xb,
    by have := t.eq;omega,Ne.symm t.ne⟩

theorem gateLimit108 (t : S.Rect108 a b x y c k l)
    (h : S.mem (S.F+b-mult x i)) : i<k := by
  apply Nat.lt_of_not_ge
  intro d
  have := t.eq
  exact t.ya.1.1 (S.via (S.add h (S.diffMult t.hi.1 d)) (by omega))

theorem gateTop108 (t : S.Rect108 a b x y c k l) :
    S.mem (S.F+b-mult x (k-1)) := by
  have := t.eq
  have := predMult x (show 0<k from Nat.lt_of_lt_of_le (by decide) t.kl)
  exact S.via (t.ya.1.2 _ t.hi.1 t.hi.2.1) (by omega)

def Point108 (a x y : Int) (i j r v : Nat) (c : Int) :=
  mult x i+mult y j=mult a (r+1)+mult c v

theorem gateWords108 (t : S.Rect108 a b x y c k l) {s : Nat} :
    S.F+b=word5 a b x y c r s i j v ↔
      s=0 ∧ i<k ∧ j<l ∧ Point108 a x y (k-i) (l-j) r v c := by
  have eq := t.eq
  have split (z : Int) (u w : Nat) (d : u<w) :
      mult z (w-u)+mult z u=mult z w := by rw [← mult_split,Nat.sub_add_cancel (Nat.le_of_lt d)]
  unfold Point108 word5
  rw [nextMult]
  constructor
  · intro h
    have hr := S.mult_mem t.ha.1 r
    have hv := S.mult_mem t.hk.1 v
    have hi := S.mult_mem t.hi.1 i
    have hj := S.mult_mem t.hj.1 j
    cases s with
    | succ s =>
      rw [nextMult] at h
      exact (S.gap (S.via (S.add (S.add (S.add (S.add hr (S.mult_mem t.hx.1 s)) hi) hj) hv)
        (by omega))).elim
    | zero =>
      rw [zeroMult] at h
      have d := S.gateLimit108 t (i:=i) (S.via (S.add (S.add hr hj) hv) (by omega))
      have e := S.gateLimit108 (S.flipAxis108 t) (i:=j)
        (S.via (S.add (S.add hr hi) hv) (by omega))
      have := split x i k d
      have := split y j l e
      exact ⟨rfl,d,e,by omega⟩
  rintro ⟨rfl,d,e,w⟩
  rw [zeroMult]
  have := split x i k d
  have := split y j l e
  omega

theorem rectAvoid108 (t : S.Rect108 a b x y c k l)
    (u : S.mem (mult x i+mult y j-a)) (w : S.mem (mult x r+mult y v-b))
    (h : i+r≤k) (m : j+v≤l) : False := by
  have f := S.diffMult t.hi.1 h
  have g := S.diffMult t.hj.1 m
  rw [mult_split] at f g
  have := t.eq
  exact S.gap (S.via (S.add (S.add u w) (S.add f g)) (by omega))

theorem rectPair108 (asym : S.AS) (t : S.Rect108 a b x y c k l)
    (h : i+r=k) (m : j+v=l) :
    S.mem (mult x i+mult y j-a) ∨ S.mem (mult x r+mult y v-b) ∨
    (S.P (mult x i+mult y j-a) ∧ S.P (mult x r+mult y v-b)) := by
  have eq := t.eq
  rw [← h,← m,mult_split,mult_split] at eq
  by_cases u : S.mem (mult x i+mult y j-a)
  · exact .inl u
  by_cases w : S.mem (mult x r+mult y v-b)
  · exact .inr (.inl w)
  have e : S.F-(mult x i+mult y j-a)=mult x r+mult y v-b := by omega
  have z : S.P (mult x i+mult y j-a) := ⟨asym _ u (by rw [e]; exact w),by
    intro d
    apply w
    rw [show mult x r+mult y v-b=0 by omega]
    exact S.zero⟩
  exact .inr (.inr ⟨z,by rw [← e];exact S.reflect asym z⟩)
end P20.NS
