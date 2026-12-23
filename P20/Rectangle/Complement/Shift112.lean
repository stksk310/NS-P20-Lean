module

public import P20.Rectangle.Steps.Whole111

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

theorem smallAxis112 (f : S.Rect108 a b x y c k l)
    (jl : j≤l) (hz : 0<h)
    (eq : mult x i+mult y j=mult x I+mult y J+mult c h) : I<i := by
  apply Nat.lt_of_not_ge
  intro le
  have nd := f.nd
  simp at nd
  have use := S.usesDiff f.hk hz
  simp only [Uses,zeroMult] at use
  have := S.shortSingle f.ycrit (show j<l+1 by omega) c f.hk
    (S.via (S.add (S.add (S.diffMult f.hi.1 le) (S.mult_mem f.hj.1 J)) use) (by omega))
  omega

theorem noShift112 (f : S.Stair108 a b x y c k l d e R V)
    (id0 : i<d) (jl : j+e≤l+1) (hz : 0<h)
    (eq : mult x i+mult y j=mult x I+mult y J+mult c h) : False := by
  have hd := (S.endRange108 f.toRect108 f.dx).2
  have := f.tall
  have := f.wide
  have hi := S.smallAxis112 f.toRect108 (by omega) hz eq
  have hj := S.smallAxis112 (S.flipAxis108 f.toRect108) (i:=j) (j:=i)
    (I:=J) (J:=I) (by omega) hz (by omega)
  obtain ⟨r,v,high,rr,_,pure⟩ := S.stairHigh108 f
  have nd := f.nd
  simp at nd
  have vh : v<h := by
    apply Nat.lt_of_not_ge
    intro le
    have use := S.usesDiff f.hi hi
    unfold Uses at use
    have := pure x f.hi (S.via (S.add (S.add use
      (S.diffMult f.hj.1 (Nat.le_of_lt hj))) (S.diffMult f.hk.1 le)) (by omega))
    omega
  have dx := S.diffMult f.hi.1 (show i+1≤d by omega)
  have dy := S.diffMult f.hj.1 jl
  have ra := S.usesDiff f.ha rr
  have cc := S.diffMult f.hk.1 (Nat.le_of_lt vh)
  have low := f.low
  simp only [Point108,nextMult,mult_split,zeroMult,Uses] at dx dy ra high low
  have := S.shortSingle f.ycrit (show l<l+1 by omega) a f.ha
    (S.via (S.add (S.add (S.add dx dy) (S.add ra cc))
      (S.add (S.add (S.mult_mem f.hi.1 I) (S.mult_mem f.hj.1 J))
        (S.mult_mem f.hk.1 V))) (by omega))
  omega

end P20.NS
