module

public import P20.Rectangle.Shapes.Corner108

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c p q : Int} {k l d e m n R V T W i j I J t B : Nat}

theorem noCorner108 (f : S.Corner108 a b x y c p q k l R V T W i j I J t B) : False := by
  have no := S.noLoop f.hp.1 b
  obtain ⟨g,u,w⟩ := S.extractaj_ f.toFrame (f.hp.1.2 _ f.hx.1 f.hx.2.1) no
    (S.opposite (by rw [Int.add_comm];exact f.sum) (S.cornerX108 f))
    (S.opposite (by rw [Int.add_comm];exact f.sum) (S.cornerC108 f))
  simp only [word5,zeroMult] at w
  have pa := f.pa
  have ga := S.mult_mem f.ha.1 g
  by_cases le : u≤j-1
  · have low := f.low
    simp only [Point108,nextMult,zeroMult] at low
    have cap := S.untilCrit f.ha (S.cornerPower108 f) no (m:=g)
      (S.via (S.mult_mem f.hj.1 u) (by omega))
    have x0 := S.diffMult f.hi.1 (show 1≤i by have := f.i0;omega)
    simp only [nextMult,zeroMult] at x0
    have rest := S.add (S.add x0 (S.diffMult f.hj.1 le))
      (S.add (S.diffMult f.ha.1 cap) (S.mult_mem f.hk.1 V))
    exact f.yb.1.1 (S.via rest (by omega))
  have eq := f.eq
  have last := f.last
  simp only [Point108,nextMult,zeroMult] at last
  have x0 := S.diffMult f.hi.1 (show i+1≤k by have := f.ix;have := f.I0;omega)
  have b0 := S.usesDiff f.hx f.t0
  simp only [Uses,nextMult,zeroMult] at x0 b0
  have rest := S.add (S.add x0 b0) (S.add (S.mult_mem f.hk.1 B)
    (S.add (S.diffMult f.hj.1 (show j-1≤u by omega)) ga))
  exact S.gap (S.via rest (by omega))

theorem noMiddle108 (asym : S.AS)
    (f : S.Interior108 a b x y c k l d m n R V T W i j I J) : False := by
  obtain ⟨_,_,_,_,w⟩ := S.makeCorner108 asym f
  exact S.noCorner108 w

theorem oneFlat108 (asym : S.AS)
    (f : S.Stair108 a b x y c k l d e R V)
    (g : S.Stair108 b a y x c l k n m T W) :
    S.Flat108 a x y d e ∨ S.Flat108 b y x n m := by
  by_cases u : S.Flat108 a x y d e
  · exact .inl u
  by_cases v : S.Flat108 b y x n m
  · exact .inr v
  obtain ⟨i,j,A,p,h,q⟩ := S.middle108 f u
  obtain ⟨J,I,G,r,w,s⟩ := S.middle108 g v
  have d0 := (S.endRange108 (S.flipAxis108 f.toRect108) f.ey).2
  have n0 := (S.endRange108 (S.flipAxis108 g.toRect108) g.ey).2
  have z := S.oppositeEnds108 asym f g
  rcases S.diagonal108 (S.flipAxis108 f.toRect108) f.ey g.ey with eq|eq
  · subst e
    exact (S.noMiddle108 asym
      ⟨f,g,by omega,A,G,p,h,q,r,w,s⟩).elim
  subst m
  exact (S.noMiddle108 asym
    ⟨g,f,by omega,G,A,r,w,s,p,h,q⟩).elim
end P20.NS
