module

public import P20.Rectangle.Stairs.Span110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

def Narrow110 (m M V : Nat) :=
  (m+1<M ∨ M+1<m) ∧ (m=1 ∨ M=1 ∨ (V=1 ∧ (m=2 ∨ M=2)))

theorem reverse110 (s : Narrow110 m M v) : Narrow110 M m v := by
  unfold Narrow110 at *
  omega

theorem compare110 (f : S.Mix109 a b x y c k l u v) (sum : p+q=S.F)
    (s : S.Profile110 x a b c w p k m v d)
    (t : S.Profile110 y a b c w q l M v d)
    (use : S.Uses (x+y) w) (twice : 1<n → S.mem (x+y-w-w))
    (hm : 0<m) (hM : 0<M) (hn : 0<n) : Narrow110 m M n := by
  obtain ⟨H,C,g,r,i0⟩ := s
  obtain ⟨D,B,j0,z0,h0⟩ := t
  have far := S.jump110 f g j0 i0 h0
  have thin := S.thin110 f.hi f.hj f.hx use sum r z0
  have := thin.2
  have bd : 1<m → 1<M → n≤1 := fun x0 y0 =>
    Nat.le_of_not_gt fun g0 => thin.2 (by omega) (by omega) (twice g0)
  unfold Narrow110
  have := thin.1
  by_cases lt : 1<m ∧ 1<M
  · have := bd lt.1 lt.2
    omega
  omega

theorem both110 (f : S.Mix109 a b x y c k l u v) :
    (1<u+1 → S.mem (x+y-a-a)) ∧ (1<v+1 → S.mem (x+y-c-c)) := by
  have eq := f.swap
  constructor
  · intro g
    have h0 := S.diffMult f.ha.1 (show 1+1≤u+1 by omega)
    simp only [nextMult,zeroMult] at h0 eq
    have m0 := S.mult_mem f.hk.1 (v+1)
    rw [nextMult] at m0
    exact S.via (S.add h0 m0) (by omega)
  intro g
  have h0 := S.diffMult f.hk.1 (show 1+1≤v+1 by omega)
  simp only [nextMult,zeroMult] at h0 eq
  have m0 := S.mult_mem f.ha.1 (u+1)
  rw [nextMult] at m0
  exact S.via (S.add h0 m0) (by omega)

theorem flipLane110 (t : S.Lane109 x y b p k l) : S.Lane109 y x b p l k := by
  obtain ⟨_,_,_,r⟩ := t
  exact ⟨_,_,_,S.stripFlip109 r⟩

theorem sided110 (f : S.Frame z b x y w) (hp : S.P p) (hq : S.P q)
    (sum : p+q=S.F) (neq : p≠q) (uz : S.Uses (x+y) z) (uw : S.Uses (x+y) w)
    (r : S.Strip109 x y z (p+b) k l i j n)
    (g : S.Strip109 x y w (q+z) k l I J N)
    (t : S.Lane109 x y b (p+w) k l)
    {i' j' n' I' J' N'}
    (R : S.Strip109 x y z (q+b) k l i' j' n')
    (G : S.Strip109 x y w (p+z) k l I' J' N')
    (T : S.Lane109 x y b (q+w) k l) :
    ¬ (0<i'+I ∧ 0<j'+J ∧ 0<i+I' ∧ 0<j+J') := by
  rintro ⟨u0,v0,u1,v1⟩
  obtain ⟨B,eq,_⟩ := S.thirdPure109 f.hi f.hj f.hx f.ha f.hk uz uw sum t R g u0 v0
  obtain ⟨C,eq',_⟩ := S.thirdPure109 f.hi f.hj f.hx f.ha f.hk uz uw
    (by omega : q+p=S.F) T r G u1 v1
  exact neq (S.equalP109 hp hq f.hx eq eq')
end P20.NS
