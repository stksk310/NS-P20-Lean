module

public import P20.Rectangle.Flat.Types113

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem low113 (B : S.Block113 a b x y c p q k l d m R V T W r v t w i j h I J s) (ii : I=m) (jj : J=1) :
    j+2=l ∧ i+1=min d m ∧ h=v ∧ v=W+1 ∧ V=0 ∧ S.Uses (p+y) x ∧
    q+c=mult b T+mult x (d-1-i)+y := by
  have f := B.f
  have := B.g.tall
  have := B.ll
  have := B.lim
  have := B.dm
  have := B.ik
  have := B.jl
  have := S.kind113 B
  have hv : h=v := by omega
  have qb := S.first113 B hv
  have qc := B.word
  have uy := S.usesDiff f.hj (show 0<l-j-1 by omega)
  simp only [Uses,zeroMult] at uy
  rw [jj,ii] at qc
  have by0 : S.Uses (q+b) y := S.via (S.add (S.add
    (S.mult_mem f.hi.1 (k-i-d)) uy) (S.mult_mem f.ha.1 (r+1))) (by omega)
  have cy : S.Uses (q+c) y := S.via (S.add (S.add (S.mult_mem f.hx.1 s)
    (S.mult_mem f.hi.1 (k-i-m))) uy) (by omega)
  obtain ⟨py,ny,v0⟩ := S.commonY113 B.toLevel113 by0 cy
  have j0 : j+2=l := by
    by_cases lt : j+2<l
    · have dy := S.diffMult f.hj.1 (show 2≤l-j-1 by omega)
      simp only [nextMult,zeroMult] at dy
      exact (ny (S.via (S.add (S.add (S.mult_mem f.hi.1 (k-i-d)) dy)
        (S.mult_mem f.ha.1 (r+1))) (by omega))).elim
    omega
  have i0 : i+1=min d m := by
    by_cases lt : i+1<min d m
    · have ux := S.usesDiff f.hi (show 0<k-i-d by omega)
      have vx := S.usesDiff f.hi (show 0<k-i-m by omega)
      simp only [Uses,zeroMult] at ux vx
      exact (S.separate113 B.toLevel113 (S.via (S.add (S.add ux
        (S.mult_mem f.hj.1 (l-j-1))) (S.mult_mem f.ha.1 (r+1))) (by omega))
        (S.via (S.add (S.add (S.mult_mem f.hx.1 s) vx)
          (S.mult_mem f.hj.1 (l-j-1))) (by omega))).elim
    omega
  rw [show s=T by omega,show k-i-m=d-1-i by omega,show l-j-1=1 by omega,
    nextMult,zeroMult,Int.zero_add] at qc
  exact ⟨j0,i0,hv,by omega,v0,py,qc⟩

end P20.NS
