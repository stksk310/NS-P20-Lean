module

public import P20.Rectangle.Replacement.EdgeGap109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h : Nat}

theorem blockY109 (f : S.Frame z b x y w) (cx : S.Critical x (2+1))
    (px : p+x=mult y j+mult b d+mult z n) (lt : j<2)
    (pw : p+w=x+mult b h) (pb : p+b=mult z (u+1+(u+1)+e))
    (swap : x+y=mult z (u+1)+mult w (v+1))
    (fit0 : S.mem (S.F+b-(mult z (u+1+(u+1)+e-1)+w)))
    (fit1 : S.mem (S.F+b-(y+mult z (u+e)+w))) : False := by
  have nd := f.nd
  simp at nd
  have eq : p+w=mult x 1+mult b h := by simpa using pw
  by_cases j0 : j=0
  · subst j
    simp only [zeroMult,Int.zero_add] at px
    have g : n<u+1+(u+1)+e := by
      apply Nat.lt_of_not_ge
      intro ge
      have use : S.Uses x b := S.via
        (S.add (S.mult_mem f.hx.1 d) (S.diffMult f.ha.1 ge)) (by omega)
      have := S.atomOnly f.hi _ f.hx use
      omega
    exact S.noPack109 f.hi f.hx f.hk (by omega) cx (by decide) eq px (S.mult_mem f.ha.1 n)
      (S.via (S.add fit0 (S.diffMult f.ha.1 (show n≤u+1+(u+1)+e-1 by omega))) (by omega))
  rw [show j=1 by omega,show (1:Nat)=0+1 by decide,nextMult y,zeroMult] at px
  have g : n≤u+e := by
    apply Nat.le_of_not_gt
    intro gt
    have t := S.diffMult f.ha.1 (show u+1+e≤n by omega)
    rw [Nat.add_assoc (u+1),mult_split z (u+1)] at pb
    have use : S.Uses (mult x 2) b := by
      unfold Uses
      rw [show (2:Nat)=1+1 by decide,nextMult,nextMult,zeroMult]
      exact S.via (S.add (S.add (S.mult_mem f.hx.1 d) t) (S.mult_mem f.hk.1 (v+1))) (by omega)
    have := S.shortSingle cx (show 2<2+1 by decide) _ f.hx use
    omega
  exact S.noPack109 f.hi f.hx f.hk (by omega) cx (by decide) eq
    (N:=d) (q:=y+mult z n) (by omega) (S.add f.hj.1 (S.mult_mem f.ha.1 n))
    (S.via (S.add fit1 (S.diffMult f.ha.1 g)) (by omega))
end P20.NS
