module

public import P20.Rectangle.Complement.Bound112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem exact112 (D : S.Duo112 a b x y c p q k l d e n m R V T W)
    (use : S.Uses (p+c) b) (eq : p+a=mult x i+mult y j+mult c h) :
    ∃ I J s, Point108 a x y I J s h c ∧ I+i≤k ∧ J+j≤l := by
  have f := D.f
  have sum := D.sum
  have u0 := D.sq.1.2.2.1
  have na : ¬ S.Uses (q+b-a) b := fun h0 =>
    D.hq.1.1.1 (S.via (S.add h0 f.ha.1) (by omega))
  have nc : ¬ S.Uses (q+b-a) c := fun h0 =>
    S.rev111 sum use (S.via (S.add h0 f.ha.1) (by omega))
  obtain ⟨s,I,J,w⟩ := S.extractaij_ f.toFrame u0 na nc
  have wd : S.F+b=word5 a b x y c s 0 (I+i) (J+j) h := by
    unfold word5 at w ⊢
    rw [mult_split,mult_split]
    simp only [zeroMult] at w ⊢
    omega
  obtain ⟨_,ix,jy,pt⟩ := (S.gateWords108 f.toRect108).mp wd
  exact ⟨_,_,_,pt,by omega,by omega⟩

theorem long112 (D : S.Duo112 a b x y c p q k l k e n m R V T W)
    (ne : n≤e) (use : S.Uses (p+c) b) (high : Point108 a x y k 1 r v c) :
    ∃ j, j<l ∧ p+a=mult y j+mult c v ∧ q+b=mult y (l-1-j)+mult a (r+1) := by
  have f := D.f
  obtain ⟨i,j,h,eq,_,pure⟩ := S.cleanBlock112 f.toFrame D.hp.1.1 D.sp.1.1
    D.sp.1.2.1 D.sp.2.1
  obtain ⟨I,J,s,pt,ix,jy⟩ := S.exact112 D use eq
  obtain ⟨t,w,top,_,_,_⟩ := S.stairHigh108 D.g
  have color := S.colors112 D.toDouble112 high top
  have cap := S.cut112 f top ne (by omega) pt (by omega) (by omega)
  obtain ⟨hi,hj,u0⟩ := S.touch110 f.toRect108 pt (by omega) (by omega)
  have pos := (S.flatIff108 f D.fl hi hj).mp u0
  have eq0 := f.eq
  by_cases je : e≤J
  · have := S.bound112 f pt pure f.low (by omega) (by omega) cap hi je
    have dx := S.diffMult f.hi.1 (show i+1≤k by omega)
    have dy := S.diffMult f.hj.1 (show j+n≤l by omega)
    have dc := S.diffMult f.hk.1 (show h≤w by omega)
    simp only [Point108,mult_split,nextMult,zeroMult] at top dx dy
    exact (D.sp.2.2.2.2 (S.via (S.add (S.add dx dy)
      (S.add dc (S.mult_mem f.hx.1 t))) (by omega))).elim
  have := S.bound112 f pt pure high (by omega) (by omega) cap (by omega) hj
  have := show h=v by omega
  subst h
  rw [show i=0 by omega,zeroMult,Int.zero_add] at eq
  refine ⟨j,by omega,eq,?_⟩
  have sum := D.sum
  have dy := mult_split y (l-1-j) j
  rw [Nat.sub_add_cancel (by omega)] at dy
  have := predMult y (show 0<l by omega)
  simp only [Point108,nextMult,zeroMult] at high ⊢
  omega

theorem twin112 (D : S.Duo112 a b x y c p q k l k e n m R V T W)
    (ne : n≤e) (pc : S.Uses (p+c) b) (qc : S.Uses (q+c) b) : p=q := by
  obtain ⟨r,v,high,_⟩ := S.stairHigh108 D.f
  obtain ⟨i,_,eq,_⟩ := S.long112 D ne pc high
  obtain ⟨j,_,eq',_⟩ := S.long112 (S.mirror112 D) ne qc high
  by_cases le : i≤j
  · exact (S.cap111 D.hq.1.1 D.hp.1.1 (S.via (S.diffMult D.f.hj.1 le) (by omega))).symm
  exact S.cap111 D.hp.1.1 D.hq.1.1 (S.via (S.diffMult D.f.hj.1 (show j≤i by omega)) (by omega))

end P20.NS
