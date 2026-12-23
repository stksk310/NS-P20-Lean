module

public import P20.Rectangle.Replacement.Pack109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c p q : Int} {K L r i j h w u v t U V T : Nat}

theorem doubleFit109 (f : S.Row109 a b x y c K L r)
    (cap : h≤r+r+r) (fit : Fits109 (K+K) (L+L) (r+r) i j h) :
    S.mem (S.F+b+(S.F+b)-xyz109 x y a i j h) := by
  rw [S.rowTop109 f,← xyzSum109]
  unfold Fits109 at fit
  by_cases d : h≤r+r
  · unfold xyz109
    exact S.via (S.add (S.add (S.diffMult f.hi.1 fit.1) (S.diffMult f.hj.1 fit.2.1))
      (S.diffMult f.ha.1 d)) (by omega)
  have step := mult_split a (h-(r+1)) (r+1)
  rw [Nat.sub_add_cancel (by omega)] at step
  have eq := f.swap
  have x1 := S.diffMult f.hi.1 (show i+1≤K+K by omega)
  have y1 := S.diffMult f.hj.1 (show j+1≤L+L by omega)
  have a1 := S.diffMult f.ha.1 (show h-(r+1)≤r+r by omega)
  rw [nextMult] at x1 y1
  unfold xyz109
  exact S.via (S.add (S.add x1 y1) a1) (by omega)

theorem packFail109 (f : S.Shift109 a b x y c K L r w i j h)
    (e : p+q=S.F) (z : p+b-c=xyz109 x y a u v t) (g : q+b-c=xyz109 x y a U V T)
    (m : t≤r) (n : T≤r) : ¬ Pack109 K L r i j h u v t U V T := by
  intro pack
  have t0 := S.doubleFit109 f.toRow109 (by have := f.a0;omega) pack.2.2
  rw [xyzSum109,xyzSum109,← f.eqC,← z,← g] at t0
  have c0 := S.diffMult f.hk.1 f.size
  rw [show (2:Nat)=1+1 by decide,nextMult,nextMult,zeroMult] at c0
  exact S.gap (S.via (S.add t0 c0) (by omega))

theorem flip109 (f : S.Row109 a b x y c K L r) : S.Row109 a b y x c L K r :=
  ⟨S.flipAxis108 f.toRect108,by rw [Int.add_comm];exact f.swap⟩

theorem flipShift109 (f : S.Shift109 a b x y c K L r w i j h) :
    S.Shift109 a b y x c L K r w j i h := by
  have rev (z) : Tri109 x y a z ↔ Tri109 y x a z := by
    constructor <;> rintro ⟨m,n,d,rfl⟩ <;> exact ⟨n,m,d,by unfold xyz109;omega⟩
  refine ⟨S.flip109 f.toRow109,?_,f.size,?_,f.y0,f.x0,f.a0⟩
  · have := f.lead
    simp only [FirstC109,First,rev] at this
    exact this
  have := f.eqC
  unfold xyz109 at *
  omega

theorem badEnd109 (f : S.Row109 a b x y c K L r) (hp : S.P p)
    (e : p+p=S.F) (u0 : p+b-c=xyz109 x y a K 0 r) : False := by
  have top := S.rowTop109 f
  simp only [xyz109,zeroMult] at top u0
  have t0 : S.Uses (mult y (L+1)) c := by
    unfold Uses
    rw [nextMult]
    exact S.via (hp.1.2 _ f.hj.1 f.hj.2.1) (by omega)
  have := S.shortSingle f.ycrit (by omega : L+1<L+1+1) _ f.hk t0
  have nd := f.nd
  simp at nd;omega

def End109 (x b c p : Int) (K i : Nat) := i=1 ∧ p+b=mult x K+c

theorem packEnd109 (f : S.Shift109 a b x y c K L r w i j h)
    (hp : S.Outer108 a b x y (K+1) (L+1) p)
    (hq : S.Outer108 a b x y (K+1) (L+1) q) (e : p+q=S.F) :
    p=q ∧ (End109 x b c p K i ∨ End109 y b c p L j) := by
  obtain ⟨u,v,t,z,m⟩ := S.minimal109 f hp hq.1 e
  obtain ⟨U,V,T,g,n⟩ := S.minimal109 f hq hp.1 (by omega)
  have w0 := S.packFail109 f e z g m.ta n.ta
  have cls := packClass109 (by have := f.kl;omega) (by have := f.ll;omega)
    f.x0 f.y0 f.a0 m n w0
  rcases cls with ⟨rfl,rfl,rfl,rfl,⟨a0,rfl,rfl⟩|⟨_,rfl,rfl⟩⟩|
    ⟨rfl,rfl,rfl,rfl,⟨a0,rfl,rfl⟩|⟨_,rfl,rfl⟩⟩
  · simp only [xyz109,zeroMult] at z g
    exact ⟨by omega,.inl ⟨a0,by omega⟩⟩
  · exact (S.badEnd109 f.toRow109 hp.1 (by omega) z).elim
  · simp only [xyz109,zeroMult] at z g
    exact ⟨by omega,.inr ⟨a0,by omega⟩⟩
  exact (S.badEnd109 (S.flip109 f.toRow109) hp.1 (by omega)
    (by unfold xyz109 at z ⊢;omega)).elim
end P20.NS
