module

public import P20.Rectangle.Flat.Level113

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem residual113 (E : S.Level113 a b x y c p q k l d m R V T W r v t w) {g : Int}
    (hg : S.mem g) (use : S.Uses (q+b) g) :
    ∃ s i j, q+b-g=mult a s+mult x i+mult y j := by
  have f := E.f
  obtain ⟨s,i,j,eq⟩ := S.extractaij_ f.toFrame use
    (fun h0 => E.hq.1.1.1 (S.via (S.add h0 hg) (by omega)))
    (fun h0 => S.rev111 E.sum E.pc (S.via (S.add h0 hg) (by omega)))
  simp [word5] at eq
  exact ⟨s,i,j,eq⟩

theorem separate113 (E : S.Level113 a b x y c p q k l d m R V T W r v t w)
    (bx : S.Uses (q+b) x) (cx : S.Uses (q+c) x) : False := by
  have f := E.f
  have := E.sum
  obtain ⟨s,i,j,eq⟩ := S.residual113 E f.hi.1 bx
  obtain ⟨u,J,px⟩ := S.extractaj_ f.toFrame (E.hp.1.1.2 _ f.hi.1 f.hi.2.1)
    (S.rev111 (p:=q) (q:=p) (by omega) bx) (S.noLoop E.hp.1.1 _)
    (S.rev111 (p:=q) (q:=p) (by omega) cx)
  simp [word5] at px
  have wd : S.F+b=word5 a b x y c (s+u) 0 i (j+J) 0 := by
    simp only [word5,mult_split,zeroMult];omega
  have := S.dry113 E wd
  rw [show J=0 by omega,zeroMult,Int.add_zero] at px
  have pos : 0<s := by
    by_cases z0 : s=0
    · rw [z0,zeroMult] at eq
      rw [show j=0 by omega,zeroMult] at eq
      have nd := f.nd
      simp at nd
      have := S.shortSingle f.xcrit (show i+1<k+1 by
        obtain ⟨_,ik,jl,pt⟩ := (S.gateWords108 f.toRect108).mp wd
        have := S.touch110 f.toRect108 pt (by omega) (by omega)
        omega) a f.ha (by
          unfold Uses
          rw [nextMult]
          exact S.via E.sq.1.2.2.1 (by omega))
      omega
    omega
  have da := S.diffMult f.ha.1 (show u+1≤R by omega)
  rw [nextMult] at da
  have nd := f.nd
  simp at nd
  have := S.pureLow112 f x f.hi (S.via (S.add da
    (E.hp.1.1.2 _ f.ha.1 f.ha.2.1)) (by omega))
  omega

end P20.NS
