module

public import P20.Rectangle.Replacement.Lanes109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c p : Int} {k l u v m n i j h w U V : Nat}

theorem scalePair109 (d : x+y=mult a u+mult c v) (n : Nat) :
    mult x n+mult y n=mult a (n*u)+mult c (n*v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [nextMult,nextMult,Nat.succ_mul,Nat.succ_mul,mult_split,mult_split]
    omega

theorem pureBalance109 (hx : S.Atom x) (ha : S.Atom a) (hc : S.Atom c)
    (ax : a≠x) (cx : c≠x) (ac : a≠c)
    (px : S.Single (mult x m) x) (pa : S.Single (mult a h) a)
    (pc : S.Single (mult c w) c)
    (eq : mult x m+mult a U+mult c V=mult a h+mult c w) :
    m=0 ∧ h=U ∧ w=V := by
  by_cases d : h<U
  · have f := S.usesDiff ha d
    unfold Uses at f
    exact (ac (pc _ ha (S.via (S.add (S.add (S.mult_mem hx.1 m) f)
      (S.mult_mem hc.1 V)) (by omega)))).elim
  by_cases g : w<V
  · have f := S.usesDiff hc g
    unfold Uses at f
    exact (ac (pa _ hc (S.via (S.add (S.add (S.mult_mem hx.1 m) f)
      (S.mult_mem ha.1 U)) (by omega))).symm).elim
  have a0 := S.diffMult ha.1 (show U≤h by omega)
  have c0 := S.diffMult hc.1 (show V≤w by omega)
  have h0 : h=U := by
    by_cases r : h=U
    · exact r
    have f := S.usesDiff ha (show U<h by omega)
    unfold Uses at f
    exact (ax (px _ ha (S.via (S.add f c0) (by omega)))).elim
  have w0 : w=V := by
    by_cases r : w=V
    · exact r
    have f := S.usesDiff hc (show V<w by omega)
    unfold Uses at f
    exact (cx (px _ hc (S.via (S.add f a0) (by omega)))).elim
  subst U;subst V
  by_cases r : m=0
  · exact ⟨r,rfl,rfl⟩
  have := posMult hx.2.1 (show 0<m by omega)
  omega

theorem offset109 (f : S.Mix109 a b x y c k l u v)
    (p : Point108 a x y i j h w c) (pos : 0<j) (le : j≤i) (bd : i≤k)
    (pa : S.Single (mult a h) a) (pc : S.Single (mult c w) c) :
    i=j ∧ h+1=j*(u+1) ∧ w=j*(v+1) := by
  have xu := mult_split x (i-j) j
  rw [Nat.sub_add_cancel le] at xu
  have step := scalePair109 f.swap j
  have jp : 0<j*(u+1) := Nat.mul_pos pos (by omega)
  have z := predMult a jp
  unfold Point108 at p
  rw [nextMult a] at p
  have nd := f.nd
  simp at nd
  have := S.pureBalance109 f.hi f.ha f.hk (by omega) (by omega) (by omega)
    (S.shortSingle f.xcrit (show i-j<k+1 by omega)) pa pc
    (U:=j*(u+1)-1) (V:=j*(v+1)) (by omega)
  omega

theorem line109 (f : S.Mix109 a b x y c k l u v)
    (e : S.F+b=mult x i+mult y j+mult a h+mult c w)
    (pa : S.Single (mult a h) a) (pc : S.Single (mult c w) c) :
    ∃ d, 0<d ∧ i+d=k ∧ j+d=l ∧ h+1=d*(u+1) ∧ w=d*(v+1) := by
  have t := (S.gateWords108 f.toRect108 (r:=h) (s:=0) (i:=i) (j:=j) (v:=w)).mp
    (by simp only [word5,zeroMult];omega)
  obtain ⟨_,h0,w0,p⟩ := t
  by_cases h1 : l-j≤k-i
  · have := S.offset109 f p (by omega) h1 (by omega) pa pc
    exact ⟨l-j,by omega,by omega,by omega,this.2⟩
  have := S.offset109 (S.mixAxis109 f) (pointRev108 p) (by omega) (by omega) (by omega) pa pc
  exact ⟨k-i,by omega,by omega,by omega,this.2⟩
end P20.NS
