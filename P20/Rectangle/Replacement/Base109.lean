module

public import P20.Rectangle.Shapes.Final108

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c p q z : Int} {K L r i j h w : Nat}

structure Row109 (a b x y c : Int) (K L r : Nat) : Prop
    extends S.Rect108 a b x y c (K+1) (L+1) where
  swap : x+y=mult a (r+1)

def xyz109 (x y a : Int) (i j h : Nat) := mult x i + mult y j + mult a h
def Tri109 (x y a z : Int) := ∃ i j h, z=xyz109 x y a i j h

theorem triAdd109 {u v} (f : Tri109 x y a u) (g : Tri109 x y a v) :
    Tri109 x y a (u+v) := by
  obtain ⟨i,j,h,rfl⟩ := f
  obtain ⟨I,J,H,rfl⟩ := g
  exact ⟨i+I,j+J,h+H,by simp only [xyz109,mult_split];omega⟩

theorem triMem109 (f : S.Row109 a b x y c K L r) (t : Tri109 x y a z) : S.mem z := by
  obtain ⟨i,j,h,rfl⟩ := t
  exact S.add (S.add (S.mult_mem f.hi.1 _) (S.mult_mem f.hj.1 _)) (S.mult_mem f.ha.1 _)

theorem triNorm109 (swap : x+y=mult a (r+1)) (t : Tri109 x y a z) :
    ∃ i j h, h≤r ∧ z=xyz109 x y a i j h := by
  obtain ⟨i0,j0,h0,eq⟩ := t
  obtain ⟨v,e⟩ := least (fun h => ∃ i j, z=xyz109 x y a i j h) h0 ⟨i0,j0,eq⟩
  obtain ⟨i,j,w⟩ := e.1
  refine ⟨i,j,v,?_,w⟩
  by_cases d : v≤r
  · exact d
  have s := mult_split a (v-(r+1)) (r+1)
  rw [Nat.sub_add_cancel (by omega)] at s
  apply False.elim
  apply e.2 (v-(r+1)) (by omega)
  exact ⟨i+1,j+1,by unfold xyz109 at *;rw [nextMult x,nextMult y];omega⟩

theorem rowTop109 (f : S.Row109 a b x y c K L r) :
    S.F+b=xyz109 x y a K L r := by
  have h := f.eq
  have s := f.swap
  simp only [nextMult] at h s
  unfold xyz109
  omega

theorem triDiff109 (f : S.Row109 a b x y c K L r)
    (u : i≤K) (v : j≤L) (g : h≤r) :
    Tri109 x y a (S.F+b-xyz109 x y a i j h) := by
  refine ⟨K-i,L-j,r-h,?_⟩
  have h1 := mult_split x (K-i) i
  have h2 := mult_split y (L-j) j
  have h3 := mult_split a (r-h) h
  rw [Nat.sub_add_cancel u] at h1
  rw [Nat.sub_add_cancel v] at h2
  rw [Nat.sub_add_cancel g] at h3
  rw [S.rowTop109 f]
  unfold xyz109
  omega

theorem triCap109 (f : S.Row109 a b x y c K L r)
    (w0 : S.mem (S.F+b-xyz109 x y a i j h)) : i≤K ∧ j≤L := by
  unfold xyz109 at w0
  have a0 := S.mult_mem f.ha.1 h
  have u := S.gateLimit108 f.toRect108 (i:=i)
    (S.via (S.add w0 (S.add (S.mult_mem f.hj.1 j) a0)) (by omega))
  have v := S.gateLimit108 (S.flipAxis108 f.toRect108) (i:=j)
    (S.via (S.add w0 (S.add (S.mult_mem f.hi.1 i) a0)) (by omega))
  omega

theorem triCompl109 (f : S.Row109 a b x y c K L r)
    (t : Tri109 x y a z) (m : S.mem (S.F+b-z)) :
    Tri109 x y a (S.F+b-z) := by
  obtain ⟨i,j,h,v,rfl⟩ := triNorm109 f.swap t
  have u := S.triCap109 f m
  exact S.triDiff109 f u.1 u.2 v

theorem triSplit109 (f : S.Row109 a b x y c K L r)
    (m : S.mem z) (n : ¬S.Uses z b) :
    ∃ w, Tri109 x y a (z-mult c w) := by
  obtain ⟨h,i,j,w,s⟩ := S.extractaijk_ f.toFrame m n
  simp only [word5,zeroMult] at s
  exact ⟨w,i,j,h,by unfold xyz109;omega⟩

theorem outerLimit109 (f : S.Rect108 a b x y c (K+1) (L+1))
    (hp : S.P p) (d : p+b≠mult x (K+1)) (t : S.mem (p+b-mult x i)) :
    i≤K := by
  by_cases h : i≤K
  · exact h
  have m := S.diffMult f.hi.1 (show K+1≤i by omega)
  exact (S.excludes f.xb.1 hp.1 (by omega) (S.via (S.add m t) (by omega))).elim

theorem outerAvoid109 (f : S.Row109 a b x y c K L r)
    (hp : S.Outer108 a b x y (K+1) (L+1) p) (hq : S.P q) (e : p+q=S.F) :
    ¬Tri109 x y a (p+b) := by
  intro t
  obtain ⟨i,j,h,v,u⟩ := triNorm109 f.swap t
  unfold xyz109 at u
  have a0 := S.mult_mem f.ha.1 h
  have m := S.outerLimit109 f.toRect108 hp.1 hp.2.2.1 (i:=i)
    (S.via (S.add (S.mult_mem f.hj.1 j) a0) (by omega))
  have n := S.outerLimit109 (S.flipAxis108 f.toRect108) hp.1 hp.2.2.2.2 (i:=j)
    (S.via (S.add (S.mult_mem f.hi.1 i) a0) (by omega))
  have := S.triMem109 f (S.triDiff109 f m n v)
  unfold xyz109 at this
  exact hq.1.1 (S.via this (by omega))
end P20.NS
