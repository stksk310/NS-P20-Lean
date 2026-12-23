module

public import P20.Rectangle.Replacement.InteriorC109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h : Nat}

theorem stripFlip109 (f : S.Strip109 x y z p k l i j n) :
    S.Strip109 y x z p l k j i n :=
  ⟨by unfold xyz109;rw [Int.add_comm (mult y j)];exact f.eq,
    f.sep.symm,f.ny,f.nx,f.pos,f.pure⟩

def Edge109 (x y a b c p : Int) (k l u v : Nat) :=
  l=2 ∧ p+y=mult x k ∧ p+c=y+mult a u ∧
    p+b=mult x (k-1)+mult c (v+2) ∧ (∃ n, p+a=mult b n ∧ S.Single (p+a) b)

theorem insideA109 (f : S.Mix109 a b x y c k l u v) (hp : S.P p) (sum : p+p=S.F)
    (h0 : 0<j) (h1 : j+1=l)
    (g : S.Strip109 x y c (p+a) k l 0 j (v+1))
    (r : ∃ n, p+c=mult b n ∧ S.Single (p+c) b) : False := by
  obtain ⟨H,w,s⟩ := r
  have h := S.midOne109 f.toFrame f.ycrit f.swap hp sum w g
  have l0 : l=2 := by omega
  have j0 : j=1 := by omega
  subst l j
  have e0 := g.eq
  simp [xyz109] at e0
  cases k with
  | zero => have := f.kl;omega
  | succ K => exact S.midA109 f hp sum (by simpa using e0) w s

theorem insideC109 (f : S.Mix109 a b x y c k l u v) (hp : S.P p) (sum : p+p=S.F)
    (h0 : 0<j) (h1 : j+1=l) (h2 : i+1=k)
    (g : S.Strip109 x y a (p+c) k l 0 j u)
    (t : S.Strip109 x y c (p+b) k l i 0 (v+2))
    (r : ∃ n, p+a=mult b n ∧ S.Single (p+a) b) : S.Edge109 x y a b c p k l u v := by
  have frame : S.Frame c b x y a := by
    refine ⟨f.hk,f.hx,f.hi,f.hj,f.ha,?_,?_⟩
    · intro z0 hz
      have := f.gen z0 hz
      omega
    have nd := f.nd
    simp at nd ⊢
    omega
  obtain ⟨H,w,s⟩ := r
  have h := S.midOne109 frame f.ycrit (f.swap.trans (Int.add_comm _ _)) hp sum w g
  have l0 : l=2 := by omega
  have j0 : j=1 := by omega
  subst l j k
  have e0 := g.eq
  have e1 := t.eq
  have pc : p+c=y+mult a u := by simpa [xyz109] using e0
  exact ⟨rfl,S.midC109 f hp sum pc w,pc,by simpa [xyz109] using e1,H,w,s⟩
end P20.NS
