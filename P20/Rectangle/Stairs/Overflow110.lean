module

public import P20.Rectangle.Stairs.Interior110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

theorem overCount110 (f : S.Frame z b x y w) (cx : S.Critical x (k+1))
    (swap : x+y=mult z u+mult w v) (ss : S.Single (mult z (l*u+d)) z)
    (qx : q+x=xyz109 z y w n j h) (qz : q+z=mult x I+mult w N)
    (jl : j<l) (ik : I+l≤k) : u+d≤n := by
  have step := scalePair109 swap j
  have nd := f.nd
  simp at nd
  unfold xyz109 at qx
  have eq : mult x (I+1+j)+mult w N =
      mult z (n+1+j*u)+mult w (h+j*v) := by
    rw [mult_split x,mult_split z,mult_split w,nextMult x,nextMult z]
    omega
  have lt : I+1+j<k+1 := by omega
  by_cases ge : N≤h+j*v
  · have use := S.usesDiff f.ha (show 0<n+1+j*u by omega)
    simp only [Uses,zeroMult] at use
    have mx : S.Uses (mult x (I+1+j)) z :=
      S.via (S.add use (S.diffMult f.hk.1 ge)) (by omega)
    have := S.shortSingle cx lt _ f.ha mx
    omega
  apply Nat.le_of_not_gt
  intro low
  have bound := Nat.mul_le_mul_right u (show j+1≤l by omega)
  rw [Nat.succ_mul] at bound
  have mz := S.diffMult f.ha.1 (show n+1+j*u≤l*u+d by omega)
  have use := S.usesDiff f.hi (show 0<I+1+j by omega)
  simp only [Uses,zeroMult] at use
  have mx : S.Uses (mult z (l*u+d)) x :=
    S.via (S.add (S.add mz use) (S.diffMult f.hk.1 (show h+j*v≤N by omega))) (by omega)
  have := ss _ f.hi mx
  omega

theorem over110 (r : S.Rect108 a b x y c k l) (f : S.Frame z b x y w)
    (swap : x+y=mult z (u+1)+mult w (v+1)) (sum : p+q=S.F) (hq : S.P q)
    (t : S.Strip109 x y z (p+b) k l i 0 (l*(u+1)+d))
    (s : S.Strip109 x y w (q+z) k l I 0 N)
    (pos : 0<i) (e0 : i+I+l=k) : S.mem (q+x-mult z (u+1+d)) := by
  have ux := S.stripX109 f.hi f.ha t pos
  have nb := S.opposite sum ux
  obtain ⟨A,J,B,g⟩ := S.extractajk_ f (hq.1.2 _ f.hi.1 f.hi.2.1) nb (S.noLoop hq.1 _)
  simp only [word5,zeroMult,Int.add_zero] at g
  have lt : J<l := by
    apply Nat.lt_of_not_ge
    intro ge
    have rest := S.add (S.add (S.mult_mem f.ha.1 A) (S.diffMult f.hj.1 ge)) (S.mult_mem f.hk.1 B)
    have := S.pos rest
    by_cases eq : q+x=mult y l
    · have := r.eq
      exact r.xa.1.1 (S.via ux (by omega))
    exact nb (S.via (r.yb.1.2 _ rest (by omega)) (by omega))
  have qz := s.eq
  simp only [xyz109,zeroMult,Int.add_zero] at qz
  have le := S.overCount110 f r.xcrit swap t.pure (n:=A) (j:=J) (h:=B)
    (by unfold xyz109;omega) qz lt (by omega)
  exact S.via (S.add (S.add (S.diffMult f.ha.1 le) (S.mult_mem f.hj.1 J))
    (S.mult_mem f.hk.1 B)) (by omega)
end P20.NS
