module

public import P20.Rectangle.Steps.Flat111

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z : Nat}

variable {M N : Nat}

theorem turnOuter111 (h : S.Outer108 a b x y k l p) :
    S.Outer108 b a y x l k p := ⟨h.1,h.2.2.2.2,h.2.2.2.1,h.2.2.1,h.2.1⟩

theorem hitC111 (asym : S.AS) (f : S.Stair108 a b x y c k l d e R V)
    (g : S.Stair108 b a y x c l k n m T W)
    (flat : S.Flat108 a x y d e) (hp : S.Outer108 a b x y k l p)
    (no : ¬ S.Uses (p+a) b) : S.Uses (p+a) c := by
  apply Classical.byContradiction
  intro nc
  obtain ⟨i,j,w⟩ := S.extractij_ f.toFrame (hp.1.1.2 _ f.ha.1 f.ha.2.1)
    (S.noLoop hp.1.1 _) no nc
  simp [word5] at w
  have fr := S.flipRow108 f.toRect108
  by_cases h : i=0
  · simp [h] at w
    have := S.ax111 (S.flipAxis108 fr) hp.1.1 w
    subst j
    exact hp.2.2.2.1 w
  by_cases h0 : j=0
  · simp [h0] at w
    have := S.ax111 fr hp.1.1 w
    subst i
    exact hp.2.1 w
  have na : ¬ S.Touch108 a x y i j := fun u0 => hp.1.1.1 (S.via u0 (by omega))
  rw [S.flatIff108 f flat (by omega) (by omega)] at na
  have hd := (S.endRange108 f.toRect108 f.dx).2
  have he := (S.endRange108 (S.flipAxis108 f.toRect108) f.ey).2
  have w0 : S.Touch108 a x y (i+1) j := by
    unfold Touch108
    rw [nextMult]
    exact S.via (hp.1.1.2 _ f.hi.1 f.hi.2.1) (by omega)
  have w1 : S.Touch108 a x y i (j+1) := by
    unfold Touch108
    rw [nextMult]
    exact S.via (hp.1.1.2 _ f.hj.1 f.hj.2.1) (by omega)
  rw [S.flatIff108 f flat (by omega) (by omega)] at w0 w1
  rw [show i=d-1 by omega,show j=e-1 by omega] at w
  have h1 := (S.eta108 asym f g (by rw [←w,Int.add_sub_cancel];exact hp.1)).1
  exact hp.2.2.2.2 (by omega)

theorem tooFar111 (f : S.Stair108 a b x y c k l d e R V)
    (sum : p+q=S.F) (na : ¬ S.Uses (p+b) a)
    (w : q+c=mult x I+mult y J) (ik : I<k) : l<J+e := by
  apply Nat.lt_of_not_ge
  intro le
  have r0 := (S.stairHigh108 f)
  obtain ⟨_,_,_,lt,_⟩ := r0
  have ar := S.usesDiff f.ha (show 0<R by omega)
  have dx := S.diffMult f.hi.1 (show I+1≤k by omega)
  have dy := S.diffMult f.hj.1 le
  have eq := f.eq
  have low := f.low
  simp only [Point108,Uses,nextMult,zeroMult,mult_split] at low ar dx dy
  exact na (S.via (S.add (S.add dx dy) (S.add (S.add ar f.hk.1)
    (S.mult_mem f.hk.1 V))) (by omega))

end P20.NS
