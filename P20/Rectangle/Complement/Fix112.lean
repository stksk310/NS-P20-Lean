module

public import P20.Rectangle.Complement.Close112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

structure Center112 (a b x y c p : Int) (k l e n m R V T W r v t w j : Nat) : Prop
    extends S.Duo112 a b x y c p p k l k e n m R V T W where
  ne : n≤e
  pc : S.Uses (p+c) b
  high : Point108 a x y k 1 r v c
  top : Point108 b y x n 1 t w c
  rv : r<R
  cap : V+W<v ∧ V+W<w
  pure : S.Single (mult c v) c
  jl : j<l
  pa : p+a=mult y j+mult c v
  pb : p+b=mult y (l-1-j)+mult a (r+1)

theorem noEnd112 (f : S.Stair108 a b x y c k l k e R V)
    (high : Point108 a x y k 1 r v c)
    (pt : Point108 a x y k J s h c) (jl : J≤l) (rs : r<s) (sr : s≤R) : False := by
  have nd := f.nd
  simp at nd
  have hj := (S.touch110 f.toRect108 pt (by omega) jl).2.1
  have dy := S.diffMult f.hj.1 hj
  simp only [Point108,nextMult,zeroMult] at high pt dy
  by_cases le : v≤h
  · have u0 := S.usesDiff f.ha rs
    unfold Uses at u0
    have := S.shortSingle f.ycrit (show J<l+1 by omega) a f.ha
      (S.via (S.add (S.add u0 f.hj.1) (S.diffMult f.hk.1 le)) (by omega))
    omega
  have u0 := S.usesDiff f.hk (show h<v by omega)
  unfold Uses at u0
  have := S.pureLow112 f c f.hk (S.via (S.add (S.add dy u0)
    (S.add (S.mult_mem f.ha.1 r) (S.diffMult f.ha.1 sr))) (by omega))
  omega

theorem fixJ112 (E : S.Center112 a b x y c p k l e n m R V T W r v t w j) :
    j+2=e := by
  have f := E.f
  have := f.eq
  have := E.sum
  have := E.pb
  have := E.rv
  have := E.jl
  have := E.cap
  have := f.tall
  have := f.wide
  have he := (S.endRange108 (S.flipAxis108 f.toRect108) f.ey).2
  have upper : j+2≤e := by
    by_cases gt : l-1-j+e≤l
    · have dy := S.diffMult f.hj.1 gt
      have dx := S.diffMult f.hi.1 (show 1≤k by omega)
      have ra := S.diffMult f.ha.1 (show r+1≤R by omega)
      have low := f.low
      simp only [Point108,mult_split,nextMult,zeroMult] at low dx dy ra
      have pb := E.pb
      rw [nextMult a] at pb
      exact (E.hp.1.1.1 (S.via (S.add (S.add dy dx)
        (S.add ra (S.mult_mem f.hk.1 V))) (by omega))).elim
    omega
  by_cases lt : j+2<e
  · have dy := predMult y (show 0<l-1-j by omega)
    obtain ⟨A,B,X,Y,C,eq⟩ := S.factor5 f.toFrame (E.hp.1.1.2 _ f.hj.1 f.hj.2.1)
    have wd : S.F+b=word5 a b x y c (A+(r+1)) B X (Y+(l-1-j-1)) C := by
      unfold word5 at eq ⊢
      rw [mult_split a A,mult_split y Y];omega
    obtain ⟨_,ix,iy,pt⟩ := (S.gateWords108 f.toRect108).mp wd
    have cap := S.cut112 f E.top E.ne (by omega) pt (by omega) (by omega)
    obtain ⟨hi,hj,u0⟩ := S.touch110 f.toRect108 pt (by omega) (by omega)
    have pos := (S.flatIff108 f E.fl hi hj).mp u0
    rw [show k-X=k by omega] at pt
    exact (S.noEnd112 f E.high pt (by omega) (by omega) cap).elim
  omega

end P20.NS
