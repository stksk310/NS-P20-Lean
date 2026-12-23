module

public import P20.Rectangle.Steps.Returns111

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z : Nat}

theorem noB111 (t : S.Last111 a b x y c p q k l e R V T W v) :
    ¬ S.Uses (q+a) b := by
  intro h0
  have f := t.f
  have sum := t.sum
  obtain ⟨pc,ab,qb,pa⟩ := S.returns111 t
  have rb : S.Uses (p+b) c := by
    apply Classical.byContradiction
    intro nc
    exact S.noXY111 t (S.xy111 t.toStep111 t.hp t.hq sum (S.rev111 (by omega) h0) nc)
  obtain ⟨m,n,u0⟩ := S.extractij_ f.toFrame (t.hq.2 _ f.hk.1 f.hk.2.1)
    (S.rev111 sum pa) (S.rev111 sum rb) (S.noLoop t.hq _)
  simp [word5] at u0
  have := f.eq
  have nd := f.nd
  simp at nd
  unfold Uses at pa
  have mk : m<k := by
    apply Nat.lt_of_not_ge
    intro le
    exact f.yb.1.1 (S.via (S.add pa (S.add (S.diffMult f.hi.1 le)
      (S.mult_mem f.hj.1 n))) (by omega))
  have nl : n<l := by
    apply Nat.lt_of_not_ge
    intro le
    exact f.xb.1.1 (S.via (S.add pa (S.add (S.diffMult f.hj.1 le)
      (S.mult_mem f.hi.1 m))) (by omega))
  have hm : 1≤m := by
    by_cases w : m=0
    · rw [w,zeroMult] at u0
      have := S.shortSingle f.ycrit (show n+1<l+1 by omega) c f.hk
        (by unfold Uses;rw [nextMult];exact S.via (t.hq.2 _ f.hj.1 f.hj.2.1) (by omega))
      omega
    omega
  have hn : n≤2 := by
    apply Nat.le_of_not_gt
    intro gt
    have z0 := S.touchUp108 f.hi f.hj (S.swapTouch108
      (show S.Touch108 b y x (2+1) 1 by simpa [Touch108] using t.g.dx.1)) hm gt
    exact S.rev111 sum rb (S.via z0 (by omega))
  have := t.jy
  have := t.tall
  have u := S.diffMult f.hi.1 (show m≤k-1 by omega)
  have w := S.diffMult f.hj.1 (show n+2≤l by omega)
  rw [mult_split] at w
  have := S.shortSingle f.ycrit (show l<l+1 by omega) c f.hk
    (S.via (S.add (S.add u w) (S.mult_mem f.hk.1 (V+1))) (by omega))
  omega

end P20.NS
