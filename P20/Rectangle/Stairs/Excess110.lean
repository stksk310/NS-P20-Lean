module

public import P20.Rectangle.Stairs.Overflow110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

theorem overRow110 (r : S.Rect108 a b x y c k l) (f : S.Frame z b x y w)
    (swap : x+y=mult z (u+1)+mult w (v+1)) (sum : p+q=S.F) (hq : S.P q)
    (t : S.Strip109 x y z (p+b) k l i 0 (l*(u+1)+d))
    (s : S.Strip109 x y w (q+z) k l I 0 N)
    (pos : 0<i) (e0 : i+I+l=k)
    (g : S.Strip109 x y z (q+b) k l j 0 (m*(u+1)+d))
    (e1 : j+m=k) (hm : 0<m) :
    1<m ∧ S.mem (mult x (j+1)+mult z ((m-1)*(u+1))-b) := by
  have over := S.over110 r f swap sum hq t s pos e0
  have eq := g.eq
  simp only [xyz109,zeroMult,Int.add_zero] at eq
  have mul : m*(u+1)+d=(m-1)*(u+1)+(u+1+d) := by
    have h0 := Nat.succ_mul (m-1) (u+1)
    rw [show (m-1).succ=m by omega] at h0
    omega
  rw [mul,mult_split] at eq
  have h0 : S.mem (mult x (j+1)+mult z ((m-1)*(u+1))-b) := by
    rw [nextMult];exact S.via over (by omega)
  refine ⟨?_,h0⟩
  by_cases ge : 1<m
  · exact ge
  rw [show j+1=k by omega,show m-1=0 by omega,Nat.zero_mul,zeroMult,Int.add_zero] at h0
  exact (r.xb.1.1 h0).elim

theorem overAxis110 (r : S.Rect108 a b x y c k l) (f : S.Frame z b x y w)
    (swap : x+y=mult z (u+1)+mult w (v+1)) (sum : p+q=S.F) (hq : S.P q)
    (t : S.Strip109 x y z (p+b) k l i 0 (l*(u+1)+d))
    (s : S.Strip109 x y w (q+z) k l I 0 N)
    (pos : 0<i) (e0 : i+I+l=k)
    (g : S.Strip109 x y w (p+z) k l j J h) : j=0 := by
  have over := S.over110 r f swap sum hq t s pos e0
  have use := S.usesDiff f.ha (show 0<u+1+d by omega)
  simp only [Uses,zeroMult] at use
  have no : ¬ S.Uses (p+z) x := S.opposite (show q+p=S.F by omega)
    (S.via (S.add over use) (by omega))
  by_cases e : j=0
  · exact e
  have m0 := (S.stripTail109 g f.hi f.hj f.hk).2.1 (by omega)
  exact (no (S.via (S.add m0 f.hk.1) (by omega))).elim

theorem lineGap110 (f : S.Mix109 a b x y c k l u v)
    (e0 : j+m=k) (hm : 1<m) (lt : m≤l) :
    ¬S.mem (mult x (j+1)+mult c ((m-1)*(v+1))-b) := by
  intro mem
  have step := scalePair109 f.swap (m-1)
  have eq := f.eq
  have x0 := mult_split x (j+1) (m-1)
  have y0 := mult_split y (l-(m-1)) (m-1)
  rw [show j+1+(m-1)=k by omega] at x0
  rw [Nat.sub_add_cancel (by omega)] at y0
  have ma := S.usesDiff f.ha (Nat.mul_pos (show 0<m-1 by omega) (show 0<u+1 by omega))
  simp only [Uses,zeroMult] at ma
  exact S.gap (S.via (S.add (S.add mem ma) (S.mult_mem f.hj.1 (l-(m-1)))) (by omega))
end P20.NS
