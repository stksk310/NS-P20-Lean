module

public import P20.Rectangle.Complement.Long112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem front112 (E : S.Edge112 a b x y c p q k l e n R V T W r v w) :
    q+a=mult y (l-(min e n-1+n))+mult c (w+1) := by
  have := E.sum
  have := E.f.eq
  have := E.pc
  have := E.f.wide
  have := E.f.tall
  have := E.g.wide
  have := E.pos
  have top := E.top
  have dx := predMult x (show 0<k by omega)
  have dy := mult_split y (l-(min e n-1+n)) (min e n-1+n)
  rw [Nat.sub_add_cancel (by omega),mult_split] at dy
  simp only [Point108,nextMult,zeroMult] at top ⊢
  omega

theorem mono112 (f : S.Rect108 a b x y c k l)
    (eq : mult y i+mult c v=mult y j+mult c w)
    (_hi : i≤l) (hj : j≤l) (wv : w≤v) : v=w := by
  by_cases lt : w<v
  · have use := S.usesDiff f.hk lt
    unfold Uses at use
    have nd := f.nd
    simp at nd
    have := S.shortSingle f.ycrit (show j<l+1 by omega) c f.hk
      (S.via (S.add use (S.mult_mem f.hj.1 i)) (by omega))
    omega
  omega

theorem match112 (E : S.Edge112 a b x y c p q k l e n R V T W r v w)
    (ne : n≤e) (qc : S.Uses (q+c) b) :
    v=w+1 ∧ p+b=mult y (n+n-2)+mult a (r+1) := by
  obtain ⟨j,lt,eq,pb⟩ := S.long112 (S.mirror112 E.toDuo112) ne qc E.high
  have front := S.front112 E
  have f := E.f
  have := E.g.wide
  have := E.pos
  rw [show min e n=n by omega] at front
  have eq0 := eq.symm.trans front
  have h : v=w+1 := by
    by_cases le : w+1≤v
    · exact S.mono112 f.toRect108 eq0 (by omega) (by omega) le
    exact (S.mono112 f.toRect108 eq0.symm (by omega) (by omega) (by omega)).symm
  rw [h] at eq0
  have jy : j=l-(n-1+n) := by
    by_cases gt : j<l-(n-1+n)
    · have := strictMult f.hj.2.1 gt;omega
    by_cases lt0 : l-(n-1+n)<j
    · have := strictMult f.hj.2.1 lt0;omega
    omega
  rw [show n+n-2=l-1-j by omega]
  exact ⟨h,pb⟩

theorem diagonal112 (E : S.Edge112 a b x y c p q k l e n R V T W r v w)
    (ne : n≤e) (qc : S.Uses (q+c) b) : e+n=l+1 := by
  rcases E.pos with z0|⟨z0,hk,lt⟩
  · exact z0
  have f := E.f
  have g := E.g
  have := g.wide
  have use : S.Touch108 b x y 1 (n-1) → False :=
    fun u0 => g.dx.2 _ (Nat.sub_lt (by omega) (by omega) : n-1<n)
      (by simpa [Touch108,Int.add_comm] using u0)
  have hp : S.P (mult x (k-1)+mult y (e-1)-a) := by
    apply Classical.byContradiction
    intro no
    exact use ((S.threshold108 E.asym f E.fl (by omega) (by omega) (by omega)
      (by omega)).mpr (.inr (.inr ⟨by omega,by omega,.inr (.inr no)⟩)))
  obtain ⟨_,_,_,_,u,high,top⟩ := S.eta108 E.asym f g hp
  have h1 := S.stairUnique108 f E.high high (by omega) f.wide f.tall
  have h2 := S.stairUnique108 g E.top top
    (S.endRange108 g.toRect108 g.dx).2 g.wide g.tall
  have := S.match112 E ne qc
  omega

end P20.NS
