module

public import P20.Rectangle.Steps.Block111

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z : Nat}

theorem hasC111 (t : S.Last111 a b x y c p q k l e R V T W v) :
    S.Uses (q+a) c := by
  apply Classical.byContradiction
  intro nc
  have f := t.f
  obtain ⟨m,n,eq⟩ := S.extractij_ f.toFrame (t.hq.2 _ f.ha.1 f.ha.2.1)
    (S.noLoop t.hq _) (S.noB111 t) nc
  simp [word5] at eq
  have := f.eq
  have := t.sum
  apply S.noXY111 t
  by_cases w : n=0
  · simp [w] at eq
    have := S.ax111 (S.flipRow108 f.toRect108) t.hq eq
    subst m
    exact .inr (.inl (by omega))
  by_cases w' : m=0
  · simp [w'] at eq
    have := S.ax111 (S.flipAxis108 (S.flipRow108 f.toRect108)) t.hq eq
    subst n
    exact .inl (by omega)
  have use : ¬ S.Touch108 a x y m n := fun u0 => t.hq.1 (S.via u0 (by omega))
  rw [S.flatIff108 f t.flat (by omega) (by omega)] at use
  have := t.jy
  have no : ¬ S.Touch108 b x y (k-m) (l-n) := by
    intro u0
    have d0 := mult_split x (k-m) m
    have d1 := mult_split y (l-n) n
    rw [Nat.sub_add_cancel (by omega)] at d0 d1
    exact t.hp.1 (S.via u0 (by omega))
  rw [t.cov _ _ (by omega) (by omega) (by omega) (by omega)] at no
  simp at no
  have d0 := mult_split x 1 m
  have d1 := mult_split y 2 n
  rw [show 1+m=k by omega] at d0
  rw [show 2+n=l by omega] at d1
  exact .inr (.inr (by omega))

theorem end111 (t : S.Last111 a b x y c p q k l e R V T W v) : False := by
  have f := t.f
  have sum := t.sum
  obtain ⟨pc,ab,qb,pa⟩ := S.returns111 t
  have rc : R-1=0 := by
    by_cases w : 0<R-1
    · have use := S.usesDiff f.ha w
      simp only [Uses,zeroMult] at use
      exact (S.rev111 sum (a:=c) (b:=a)
        (S.via (S.add (S.add (S.mult_mem f.hi.1 (k-1)) f.hj.1) use)
          (by omega)) (S.hasC111 t)).elim
    omega
  rw [rc,zeroMult] at pc
  have := f.eq
  have := t.tall
  have := t.jy
  have high := t.high
  have top := t.top
  have := f.wide
  have dx := predMult x (show 0<k by omega)
  simp only [Point108,nextMult,zeroMult] at high top
  have rest : S.mem (q+a-(mult x k-a+c+y)) := by
    have u0 := S.diffMult f.hj.1 (show 4≤l by omega)
    simp only [nextMult,zeroMult] at u0
    exact S.via u0 (by omega)
  have w := S.add rest f.hj.1
  obtain ⟨m,n,u0⟩ := S.extractij_ f.toFrame (f.xa.1.2 _ f.hk.1 f.hk.2.1)
    (fun h0 => S.noLoop t.hq a (S.usesMore h0 (S.via w (by omega))))
    (fun h0 => S.noB111 t (S.usesMore h0 (S.via w (by omega))))
    (S.noLoop f.xa.1 _)
  simp [word5] at u0
  have mk : m<k := by
    apply Nat.lt_of_not_ge
    intro le
    exact t.hq.1 (S.via (S.add (S.add (S.diffMult f.hi.1 le)
      (S.mult_mem f.hj.1 n)) (S.add rest (f.xa.1.2 _ f.hj.1 f.hj.2.1))) (by omega))
  have hn : n<2 := by
    apply Nat.lt_of_not_ge
    intro ge
    by_cases mm : m=0
    · simp [mm] at u0
      have nl : n<l := by
        apply Nat.lt_of_not_ge
        intro le
        exact t.hq.1 (S.via (S.add (S.add (S.diffMult f.hj.1 le)
          rest) (f.ya.1.2 _ f.hj.1 f.hj.2.1)) (by omega))
      have nd := f.nd
      simp at nd
      have := S.shortSingle f.ycrit (show n+1<l+1 by omega) c f.hk
        (by unfold Uses;rw [nextMult];exact S.via (f.xa.1.2 _ f.hj.1 f.hj.2.1) (by omega))
      omega
    have z0 := S.touchUp108 f.hi f.hj (S.swapTouch108
      (show S.Touch108 b y x (2+1) 1 by simpa [Touch108] using t.g.dx.1))
      (show 1≤m by omega) (show 2+1≤n+1 by omega)
    unfold Touch108 at z0
    rw [nextMult] at z0
    exact S.noB111 t (S.via (S.add rest z0) (by omega))
  have low := f.low
  have ex := S.diffMult f.hi.1 (show m≤k-1 by omega)
  have ey := S.diffMult f.hj.1 (show n+e≤l by omega)
  rw [mult_split] at ey
  simp only [Point108,nextMult,zeroMult] at low
  have nd := f.nd
  simp at nd
  have ra := S.usesDiff f.ha (S.less111 t.toStep111).1
  simp only [Uses,zeroMult] at ra
  have := S.shortSingle f.ycrit (show l<l+1 by omega) a f.ha
    (S.via (S.add (S.add ex ey) (S.add ra
      (S.add (S.mult_mem f.hk.1 V) f.hk.1))) (by omega))
  omega

end P20.NS
