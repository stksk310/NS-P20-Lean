module

public import P20.Rectangle.Replacement.Double109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c p q : Int} {K L r i j h w : Nat}

theorem noEnd109 (f : S.Row109 a b x y c K L r)
    (hp : S.P p) (mid : p+p=S.F) (end0 : p+b=mult x K+c) : False := by
  have top := S.rowTop109 f
  unfold xyz109 at top
  have pc : p+c=mult y L+mult a r := by omega
  have xb := f.xb.1.1
  rw [nextMult] at xb
  have nb : ¬S.Uses (p+x) b := S.opposite mid
    (by unfold Uses
        have d := S.diffMult f.hi.1 (show 1≤K by have := f.kl;omega)
        rw [nextMult,zeroMult] at d
        exact S.via (S.add d f.hk.1) (by omega))
  have nc : ¬S.Uses (p+x) c := by
    unfold Uses
    intro m
    exact xb (S.via m (by omega))
  obtain ⟨D,E,z⟩ := S.extractaj_ f.toFrame (hp.1.2 _ f.hi.1 f.hi.2.1)
    nb (S.noLoop hp.1 x) nc
  simp only [word5,zeroMult] at z
  have eq := f.swap
  have d : D≤r := by
    apply Nat.le_of_not_gt
    intro big
    exact hp.1.1 (S.via (S.add (S.diffMult f.ha.1 (show r+1≤D by omega))
      (S.add f.hj.1 (S.mult_mem f.hj.1 E))) (by omega))
  have nd := f.nd
  simp at nd
  have e : E≤L := by
    apply Nat.le_of_not_gt
    intro big
    have m := S.add (S.mult_mem f.ha.1 D) (S.diffMult f.hj.1 (show L+1≤E by omega))
    rw [nextMult] at m
    rw [nextMult] at eq
    have use : S.Uses (mult x 2) c := by
      unfold Uses
      rw [show (2:Nat)=1+1 by decide,nextMult,nextMult,zeroMult]
      exact S.via (S.add m f.ha.1) (by omega)
    have := S.shortSingle f.xcrit (show 2<K+1+1 by have := f.kl;omega) _ f.hk use
    omega
  have u : S.Uses c x := S.via (S.add (S.diffMult f.ha.1 d)
    (S.diffMult f.hj.1 e)) (by omega)
  have := S.atomOnly f.hk _ f.hi u
  omega

theorem rowElim109 (f : S.Row109 a b x y c K L r)
    (hp : S.Outer108 a b x y (K+1) (L+1) p)
    (hq : S.Outer108 a b x y (K+1) (L+1) q) (e : p+q=S.F)
    (no : ¬S.P (c-b)) : False := by
  have v := S.triMem109 f (S.outerOne109 f hp hq.1 e)
  have m := S.pos v
  have pos : 0<p+b-c := by
    by_cases h : p+b-c=0
    · exact (no (by rw [show c-b=p by omega];exact hp.1)).elim
    omega
  have use : S.Uses (S.F+b) c := S.via (hq.1.1.2 _ v pos) (by omega)
  obtain ⟨w,i,j,h,g⟩ := S.shift109 f use
  obtain ⟨d,s⟩ := S.packEnd109 g hp hq e
  subst q
  rcases s with h0|h0
  · exact S.noEnd109 f hp.1 e h0.2
  exact S.noEnd109 (S.flip109 f) hp.1 e h0.2
end P20.NS
