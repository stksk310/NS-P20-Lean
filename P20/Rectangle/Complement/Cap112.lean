module

public import P20.Rectangle.Complement.Axis112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem forkCap112 (E : S.Fork112 a b x y c p q k l e n R V T W r v t w)
    (pt : Point108 a x y I J s h c) (ik : I≤k) (jl : J≤l) (vh : v≤h) :
    s≤r := by
  have f := E.f
  have := f.eq
  have := E.colors
  have low := E.g.low
  have high := E.high
  apply Nat.le_of_not_gt
  intro rs
  have da := S.diffMult f.ha.1 (show r+1≤s by omega)
  simp only [Point108,nextMult,zeroMult] at pt low high da
  exact S.gap (S.via (S.add
    (S.add (S.diffMult f.hi.1 ik) (S.diffMult f.hj.1 jl))
    (S.add (S.add da (S.diffMult f.hk.1 vh))
      (S.add (S.mult_mem f.hk.1 W) (S.mult_mem f.hx.1 T)))) (by omega))

theorem forkHeight112 {L G} (big : S.LargeAS L G)
    (E : S.Fork112 a b x y c p p k l e n R V T W r v t w) : v=w+1 := by
  obtain ⟨j,pa,jl,_,pure⟩ := S.axis112 E
  have f := E.f
  have := f.eq
  have := E.sum
  have := E.g.wide
  have := E.tr
  have := E.colors
  have use := S.midUse112 big E.toDuo112
  by_cases lt : w+1<v
  · have dy := S.diffMult f.hj.1 (show j+1≤l by omega)
    have dc := S.usesDiff f.hk lt
    have high := E.high
    simp only [Point108,Uses,nextMult,zeroMult] at high dy dc pa
    exact (S.rev111 E.sum use (S.via (S.add (S.add dc dy)
      (S.add (S.mult_mem f.ha.1 r) f.ha.1)) (by omega))).elim
  rw [←Int.zero_add (mult y j),←zeroMult x] at pa
  obtain ⟨I,J,s,pt,ik,jy⟩ := S.exact112 E.toDuo112 use pa
  have cap := S.forkCap112 E pt (by omega) (by omega) (by omega)
  obtain ⟨hi,hj,u0⟩ := S.touch110 f.toRect108 pt (by omega) (by omega)
  have pos := (S.flatIff108 f E.fl hi hj).mp u0
  rcases pos with a0|a0
  · have := S.bound112 f pt pure E.high (by omega) (by omega) (by omega) a0 hj
    omega
  have := S.bound112 f pt pure f.low (by omega) (by omega) (by omega) hi a0
  omega

end P20.NS
