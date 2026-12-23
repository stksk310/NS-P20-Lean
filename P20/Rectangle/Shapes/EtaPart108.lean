module

public import P20.Rectangle.Shapes.EtaC108

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c p q : Int} {k l d e m n R V T W i j g u : Nat}

theorem etaPart108 (f : S.Stair108 a b x y c k l d e R V)
    (w : mult x (d-1)+mult y (e-1)-a+b=mult y u+mult a g) :
    ¬ S.mem (S.F+a-mult x (d-1)-b-mult c V) := by
  intro rest
  have dd := f.wide
  have he := (S.endRange108 (S.flipAxis108 f.toRect108) f.ey).2
  have low := f.low
  simp only [Point108,nextMult,zeroMult] at low
  by_cases h : e≤u
  · exact S.gap (S.via (S.add rest (S.add (S.diffMult f.hj.1 (show e-1≤u by omega))
      (S.add (S.mult_mem f.ha.1 g) (S.mult_mem f.hk.1 V)))) (by omega))
  by_cases r : g≤R
  · have dx := S.diffMult f.hi.1 (show 1≤d-1 by omega)
    simp only [nextMult,zeroMult] at dx
    have sub := S.add dx (S.add (S.diffMult f.hj.1 (show u≤e-1 by omega))
      (S.add (S.diffMult f.ha.1 r) (S.mult_mem f.hk.1 V)))
    have e0 := S.shortSingle f.ycrit (show e<l+1 by omega) _ f.hx (S.via sub (by omega))
    have nd := f.nd
    simp at nd
    omega
  have a0 := S.usesDiff f.ha (show R<g by omega)
  have := predMult y (show 0<e by have := f.tall;omega)
  unfold Uses at a0
  exact S.gap (S.via (S.add rest (S.add f.hi.1 (S.add a0
    (S.add (S.mult_mem f.hj.1 u) f.hj.1)))) (by omega))

theorem noTop108 (f : S.Stair108 a b x y c k l d e R V)
    (z : S.Stair108 b a y x c l k n m T W)
    (w : mult x (d-1)+mult y (e-1)-a+b=mult y u+mult a g)
    {t U} (p : Point108 b y x n 1 t U c) (h : V<U) : t=0 := by
  by_cases h0 : t=0
  · exact h0
  have k0 := (S.endRange108 f.toRect108 f.dx).2
  have l0 := (S.endRange108 z.toRect108 z.dx).2
  have := predMult x (show 0<d by have := f.wide;omega)
  have eq := f.eq
  have bt := S.usesDiff f.hx (show 0<t by omega)
  simp only [Point108,Uses,nextMult,zeroMult] at p bt
  exact (S.etaPart108 f w (S.via (S.add (S.add (S.diffMult f.hi.1 k0)
    (S.diffMult f.hj.1 l0)) (S.add bt (S.diffMult f.hk.1 (Nat.le_of_lt h)))) (by omega))).elim

theorem etaRep108 (f : S.Stair108 a b x y c k l d e R V)
    (z : S.Stair108 b a y x c l k n m T W)
    (ix : i+d=k+1) (jy : j+e=l+1)
    (hp : S.P (mult x (d-1)+mult y (e-1)-a)) (hq : S.P (mult x i+mult y j-b)) :
    ∃ u g, mult x (d-1)+mult y (e-1)-a+b=mult y u+mult a g := by
  have sum : mult x (d-1)+mult y (e-1)-a+(mult x i+mult y j-b)=S.F := by
    have := f.wide
    have := f.tall
    have eq := f.eq
    rw [← show d-1+i=k by omega,← show e-1+j=l by omega,mult_split,mult_split] at eq
    omega
  have nx := S.opposite (by rw [Int.add_comm];exact sum) (S.etaX108 f z ix jy hq)
  have nc := S.etaC108 f z ix jy rfl rfl hq sum
  obtain ⟨g,u,w⟩ := S.extractaj_ f.toFrame (hp.1.2 _ f.hx.1 f.hx.2.1)
    (S.noLoop hp.1 _) nx nc
  simp only [word5,zeroMult] at w
  exact ⟨u,g,by omega⟩
end P20.NS
