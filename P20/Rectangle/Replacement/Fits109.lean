module

public import P20.Rectangle.Replacement.Count109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c p q : Int} {K L r i j h w u v t : Nat}

def Fits109 (K L r i j h : Nat) :=
  i≤K ∧ j≤L ∧ (h≤r ∨ (i<K ∧ j<L))

theorem fits109 (f : S.Row109 a b x y c K L r) (cap : h≤r+r) :
    S.mem (S.F+b-xyz109 x y a i j h) ↔ Fits109 K L r i j h := by
  by_cases e : h≤r
  · exact ⟨fun m => ⟨(S.triCap109 f m).1,(S.triCap109 f m).2,.inl e⟩,
      fun m => S.triMem109 f (S.triDiff109 f m.1 m.2.1 e)⟩
  have step := mult_split a (h-(r+1)) (r+1)
  rw [Nat.sub_add_cancel (by omega)] at step
  have eq : xyz109 x y a i j h=xyz109 x y a (i+1) (j+1) (h-(r+1)) := by
    unfold xyz109
    rw [nextMult x,nextMult y]
    have := f.swap
    omega
  rw [eq]
  constructor
  · intro m
    have := S.triCap109 f m
    unfold Fits109;omega
  intro m
  unfold Fits109 at m
  exact S.triMem109 f (S.triDiff109 f (by omega) (by omega) (by omega))

theorem xyzSum109 (x y a : Int) (i j h u v t : Nat) :
    xyz109 x y a (i+u) (j+v) (h+t)=xyz109 x y a i j h+xyz109 x y a u v t := by
  simp only [xyz109,mult_split];omega

theorem shiftFit109 (f : S.Shift109 a b x y c K L r w i j h) (cap : t≤r) :
    S.mem (S.F+b-xyz109 x y a u v t-c) ↔ Fits109 K L r (i+u) (j+v) (h+t) := by
  rw [← S.fits109 f.toRow109 (by have := f.a0;omega),xyzSum109,← f.eqC]
  constructor
  · intro m
    exact S.via (S.pull109 f ⟨u,v,t,rfl⟩ m) (by omega)
  intro m
  have d := S.diffMult f.hk.1 (show 1≤w by have := f.size;omega)
  rw [nextMult,zeroMult] at d
  exact S.via (S.add m d) (by omega)

structure Minimal109 (K L r i j h u v t : Nat) : Prop where
  ux : u≤K
  vy : v≤L
  ta : t≤r
  out : ¬Fits109 K L r (i+u) (j+v) (h+t)
  dx : 0<u → Fits109 K L r (i+(u-1)) (j+v) (h+t)
  dy : 0<v → Fits109 K L r (i+u) (j+(v-1)) (h+t)
  da : 0<t → Fits109 K L r (i+u) (j+v) (h+(t-1))

theorem minimal109 (f : S.Shift109 a b x y c K L r w i j h)
    (hp : S.Outer108 a b x y (K+1) (L+1) p) (hq : S.P q) (e : p+q=S.F) :
    ∃ u v t, p+b-c=xyz109 x y a u v t ∧ Minimal109 K L r i j h u v t := by
  obtain ⟨u,v,t,d,z⟩ := triNorm109 f.swap (S.outerOne109 f.toRow109 hp hq e)
  have base : S.mem (S.F+b-xyz109 x y a u v t) := S.via (hq.1.2 _ f.hk.1 f.hk.2.1) (by omega)
  have bounds := S.triCap109 f.toRow109 base
  refine ⟨u,v,t,z,bounds.1,bounds.2,d,?_,?_,?_,?_⟩
  · intro m
    exact hq.1.1 (S.via ((S.shiftFit109 f d).mpr m) (by omega))
  · intro h0
    apply (S.shiftFit109 f d).mp
    unfold xyz109 at z ⊢
    have := predMult x h0
    exact S.via (hq.1.2 _ f.hi.1 f.hi.2.1) (by omega)
  · intro h0
    apply (S.shiftFit109 f d).mp
    unfold xyz109 at z ⊢
    have := predMult y h0
    exact S.via (hq.1.2 _ f.hj.1 f.hj.2.1) (by omega)
  intro h0
  apply (S.shiftFit109 f (by omega : t-1≤r)).mp
  unfold xyz109 at z ⊢
  have := predMult a h0
  exact S.via (hq.1.2 _ f.ha.1 f.ha.2.1) (by omega)
end P20.NS
