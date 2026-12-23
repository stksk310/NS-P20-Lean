module

public import P20.Rectangle.Replacement.Third109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h : Nat}

theorem opp109 (hx : S.Atom x) (hy : S.Atom y) (hz : S.Atom z) (hw : S.Atom w)
    (swap : x+y=mult z (u+1)+mult w (v+1))
    (sum : p+q=S.F) (r : S.Strip109 x y w (p+z) k l i j n)
    (s : S.Strip109 x y w (q+z) k l I J N)
    (mx : 0<i+I) (my : 0<j+J) :
    u=0 ∧ (i+I=1 ∨ j+J=1) := by
  have f := r.eq
  have g := s.eq
  unfold xyz109 at f g
  have eq : S.F+z+z=xyz109 x y w (i+I) (j+J) (n+N) := by
    simp only [xyz109,mult_split];omega
  unfold xyz109 at eq
  have h := S.mult_mem hw.1 (n+N)
  have t := S.mult_mem hw.1 (v+1)
  have a0 := S.usesDiff hx mx
  have b0 := S.usesDiff hy my
  simp only [Uses,zeroMult] at a0 b0
  rw [nextMult z] at swap
  have u0 : u=0 := by
    by_cases d0 : u=0
    · exact d0
    have f0 := S.usesDiff hz (show 0<u by omega)
    simp only [Uses,zeroMult] at f0
    exact (S.gap (S.via (S.add (S.add a0 b0) (S.add (S.add f0 t) h)) (by omega))).elim
  refine ⟨u0,?_⟩
  simp only [u0,zeroMult] at swap
  apply Classical.byContradiction
  intro e0
  have a1 := S.diffMult hx.1 (show 1+1≤i+I by omega)
  have b1 := S.diffMult hy.1 (show 1+1≤j+J by omega)
  simp only [nextMult,zeroMult] at a1 b1
  exact S.gap (S.via (S.add (S.add a1 b1) (S.add (S.add t t) h)) (by omega))

def Link109 (x y z w b p q : Int) (k l u v d m : Nat) :=
  ∃ i j I J, 0<m ∧ i+I+m=k ∧ j+J+m=l ∧
    S.Strip109 x y z (p+b) k l i j (m*(u+1)+d) ∧
    S.Strip109 x y w (q+z) k l I J (m*(v+1)-d) ∧ S.Lane109 x y b (p+w) k l

theorem linkTop109 {m M} (hp : S.P p) (hq : S.P q) (hx : S.Atom x) (hy : S.Atom y)
    (s : S.Link109 x y z w b p q k l u v d m)
    (t : S.Link109 x y z w b q p k l u v d M)
    (a0 : min k l ≤ m) (b0 : min k l ≤ M) : p=q := by
  obtain ⟨i,j,I,J,_,h1,h2,r,_⟩ := s
  obtain ⟨i',j',I',J',_,h3,h4,g,_⟩ := t
  have f := r.eq
  have e0 := g.eq
  have mm : M=m := by omega
  rw [mm] at e0
  unfold xyz109 at f e0
  by_cases a1 : k≤l
  · simp only [show i=0 by omega,show i'=0 by omega,zeroMult] at f e0
    exact S.equalP109 hp hq hy (n:=j) (N:=j') (w:=b-mult z (m*(u+1)+d)) (by omega) (by omega)
  simp only [show j=0 by omega,show j'=0 by omega,zeroMult] at f e0
  exact S.equalP109 hp hq hx (n:=i) (N:=i') (w:=b-mult z (m*(u+1)+d)) (by omega) (by omega)
end P20.NS
