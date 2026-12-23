module

public import P20.Rectangle.Replacement.Sharp109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h : Nat}

theorem noPack109 (hx : S.Atom x) (hb : S.Atom b) (hw : S.Atom w)
    (nw : w≠x) (cx : S.Critical x (k+1))
    (td : d<k)
    (pw : p+w=mult x d+mult b h)
    (px : p+x=mult b N+q) (mem : S.mem q) (fits : S.mem (S.F+b-(q+w))) : False := by
  by_cases ge : h≤N
  · have use : S.Uses (mult x (d+1)) w := by
      unfold Uses
      rw [nextMult]
      exact S.via (S.add mem (S.diffMult hb.1 ge)) (by omega)
    exact nw (S.shortSingle cx (show d+1<k+1 by omega) _ hw use)
  have u0 := S.usesDiff hb (show N<h by omega)
  unfold Uses at u0
  exact S.gap (S.via (S.add fits (S.add (S.add (S.mult_mem hx.1 d) hx.1) u0)) (by omega))

theorem topThin109 (f : S.Frame z b x y w) (cx : S.Critical x (k+1))
    (hp : S.P p) (sum : p+p=S.F)
    (t : S.Strip109 x y z (p+b) k l i 0 n)
    (s : S.Strip109 x y w (p+z) k l j 0 N)
    (r : S.Strip109 x y b (p+w) k l d 0 h)
    (pos : 0<d) : S.Uses (p+x) y := by
  have nd := f.nd
  simp at nd
  have nw : ¬ S.Uses (p+x) w := S.opposite sum (S.via
    (S.add ((S.stripTail109 r f.hi f.hj f.hx).2.1 pos) f.hx.1) (by omega))
  apply Classical.byContradiction
  intro ny
  obtain ⟨G,B,e0⟩ := S.extractax_ f (hp.1.2 _ f.hi.1 f.hi.2.1) (S.noLoop hp.1 _) ny nw
  simp only [word5,zeroMult] at e0
  have pb := t.eq
  have pw := r.eq
  simp only [xyz109,zeroMult,Int.add_zero] at pb pw
  have lt : G<n := by
    apply Nat.lt_of_not_ge
    intro ge
    have use : S.Uses (mult x (i+1)) b := by
      unfold Uses
      rw [nextMult]
      exact S.via (S.add (S.mult_mem f.hx.1 B) (S.diffMult f.ha.1 ge)) (by omega)
    have := S.shortSingle cx (show i+1<k+1 by have := t.nx;omega) _ f.hx use
    omega
  have uz := S.usesDiff f.ha lt
  unfold Uses at uz
  have rest := (S.stripTail109 s f.hi f.hj f.hk).1
  exact S.noPack109 f.hi f.hx f.hk (by omega) cx r.nx pw
    (N:=B) (q:=mult z G) (by omega) (S.mult_mem f.ha.1 G)
    (S.via (S.add (S.add (S.mult_mem f.hi.1 i) uz) rest) (by omega))
end P20.NS
