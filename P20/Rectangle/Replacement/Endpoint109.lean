module

public import P20.Rectangle.Replacement.Final109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h : Nat}

theorem pureEnd109 (f : S.Mix109 a b x y c k l u v)
    (eq : S.F+a=mult x i+mult b h+mult c n)
    (pb : S.Single (mult b h) b) (pc : S.Single (mult c n) c) :
    i+1=k ∧ Point108 b y x l 1 h n c := by
  have g := f.eq
  have lt : i<k := by
    apply Nat.lt_of_not_ge
    intro ge
    exact f.yb.1.1 (S.via (S.add (S.add (S.diffMult f.hi.1 ge)
      (S.mult_mem f.hx.1 h)) (S.mult_mem f.hk.1 n)) (by omega))
  have t := S.shortOfUse108 f.toRect108 (S.mixPair109 f).1
  obtain ⟨r,s,m⟩ := S.endWord108 (S.flipRow108 (S.flipAxis108 f.toRect108)) t.2.2.2
  have e0 := m
  unfold Point108 at e0
  rw [show (1:Nat)=0+1 by decide,nextMult x,zeroMult,Int.zero_add,nextMult b] at e0
  have split := mult_split x (k-(i+1)) (i+1)
  rw [Nat.sub_add_cancel (by omega),nextMult] at split
  have nd := f.nd
  simp at nd
  obtain ⟨d0,rfl,rfl⟩ := S.pureBalance109 f.hi f.hx f.hk (by omega) (by omega) (by omega)
    (S.shortSingle f.xcrit (show k-(i+1)<k+1 by omega)) pb pc
    (U:=r) (V:=s) (by omega)
  exact ⟨by omega,m⟩

def TipAxis109 (k l i j : Nat) :=
  (i+1=k ∧ j=0) ∨ (j+1=l ∧ i=0)

theorem pureTip109 (f : S.Mix109 a b x y c k l u v)
    (eq : S.F+a=mult x i+mult y j+mult b h+mult c n)
    (pb : S.Single (mult b h) b) (pc : S.Single (mult c n) c) :
    TipAxis109 k l i j := by
  by_cases g : j=0
  · subst j
    simp only [zeroMult,Int.add_zero] at eq
    exact .inl ⟨(S.pureEnd109 f eq pb pc).1,rfl⟩
  by_cases d0 : i=0
  · subst i
    simp only [zeroMult,Int.zero_add] at eq
    exact .inr ⟨(S.pureEnd109 (S.mixAxis109 f) eq pb pc).1,rfl⟩
  have u0 := (S.twoAxis109 f (i:=i) (j:=j) rfl (by omega) (by omega)).1
  unfold Uses at u0
  exact (S.gap (S.via (S.add (S.add u0 (S.mult_mem f.hx.1 h))
    (S.mult_mem f.hk.1 n)) (by omega))).elim
end P20.NS
