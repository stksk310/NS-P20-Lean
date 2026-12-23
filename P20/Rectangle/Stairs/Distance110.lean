module

public import P20.Rectangle.Replacement.Kill109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

theorem baseLine110 (f : S.Mix109 a b x y c k l u v) :
    S.F+b=mult x (k-1)+mult y (l-1)+mult a u+mult c (v+1) := by
  have h0 := f.eq
  have h1 := f.swap
  rw [nextMult a] at h1
  have := predMult x (show 0<k by have := f.kl;omega)
  have := predMult y (show 0<l by have := f.ll;omega)
  omega

theorem far110 (f : S.Mix109 a b x y c k l u v)
    (s : S.F+a=mult x (k-1)+mult b h+mult c i)
    (t : S.F+a=mult y (l-1)+mult b d+mult c j)
    (le : i≤j) : i+(v+1)<j ∧ d<h := by
  have nd := f.nd
  simp at nd
  have mx := S.mult_mem f.hi.1 (k-1)
  have my := S.mult_mem f.hj.1 (l-1)
  have dc := S.diffMult f.hk.1 le
  have lt : d<h := by
    apply Nat.lt_of_not_ge
    intro ge
    have uy := S.usesDiff f.hj (show 0<l-1 by have := f.ll;omega)
    simp only [Uses,zeroMult] at uy
    have use : S.Uses (mult x (k-1)) y := S.via
      (S.add (S.add uy (S.diffMult f.hx.1 ge)) dc) (by omega)
    exact f.dij S (S.shortSingle f.xcrit (show k-1<k+1 by omega) _ f.hj use).symm
  refine ⟨?_,lt⟩
  apply Nat.lt_of_not_ge
  intro ge
  have db := S.usesDiff f.hx lt
  unfold Uses at db
  have rest := S.diffMult f.hk.1 ge
  rw [mult_split c i] at rest
  have eq := S.baseLine110 f
  exact S.gap (S.via (S.add (S.add mx mx)
    (S.add (S.add rest db) (S.mult_mem f.ha.1 u))) (by omega))

theorem jump110 (f : S.Mix109 a b x y c k l u v)
    (s : S.F+a=mult x (k-1)+mult b h+mult c i)
    (t : S.F+a=mult y (l-1)+mult b d+mult c j)
    (di : i+e=m*(v+1)+n) (dj : j+e=M*(v+1)+n) :
    (m+1<M ∧ d<h) ∨ (M+1<m ∧ h<d) := by
  have bound (i j m M : Nat) (g : i+e=m*(v+1)+n) (w0 : j+e=M*(v+1)+n)
      (lt : i+(v+1)<j) : m+1<M := by
    apply Nat.lt_of_not_ge
    intro ge
    have := Nat.mul_le_mul_right (v+1) ge
    rw [Nat.succ_mul] at this
    omega
  rcases Nat.le_total i j with g|g
  · have z0 := S.far110 f s t g
    exact .inl ⟨bound _ _ _ _ di dj z0.1,z0.2⟩
  have z0 := S.far110 (S.mixAxis109 f) t s g
  exact .inr ⟨bound _ _ _ _ dj di z0.1,z0.2⟩
end P20.NS
