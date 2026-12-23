module

public import P20.NonAS.Exchange.SymSlot119

@[expose] public section

namespace P20.Herzog

theorem mulRange3 {r M : Int} (hr : 0<r) (h1 : -r<M*r) (h2 : M*r<3*r) : M=0 ∨ M=1 ∨ M=2 := by
  apply Classical.byContradiction; intro h
  rcases (show M≤-1 ∨ 3≤M by omega) with k|k
  · have := Int.mul_le_mul_of_nonneg_right k (Int.le_of_lt hr); omega
  · have := Int.mul_le_mul_of_nonneg_right k (Int.le_of_lt hr); omega

theorem oneNotMul {r M : Int} (hr : 2≤r) (h : 1=M*r) : False := by
  rcases (show M≤0 ∨ 1≤M by omega) with k|k
  · have := Int.mul_le_mul_of_nonneg_right k (show 0≤r by omega); omega
  · have := Int.mul_le_mul_of_nonneg_right k (show 0≤r by omega); omega

variable {a b d ra rb rd γ ε : Int}

/-- `a+d` is never a multiple of `b` in the symmetric case. -/
theorem adNM (s : Sy a b d ra rb rd γ ε) (n : Int) : a+d≠n*b := by
  intro h
  obtain ⟨M,N,_,_,e3⟩ := symLattice (x:=1) (y:=-n) (z:=1) s.ha s.hb s.hd s.ca s.cb s.cd s.e1 s.ed
    (by rw [Int.neg_mul]; omega)
  exact oneNotMul s.rd2 (M:=-N) (by rw [Int.neg_mul]; omega)

theorem bdNM (s : Sy a b d ra rb rd γ ε) (n : Int) : b+d≠n*a := by
  intro h
  obtain ⟨M,N,_,_,e3⟩ := symLattice (x:=-n) (y:=1) (z:=1) s.ha s.hb s.hd s.ca s.cb s.cd s.e1 s.ed
    (by rw [Int.neg_mul]; omega)
  exact oneNotMul s.rd2 (M:=-N) (by rw [Int.neg_mul]; omega)

/-- `a+b=n·d` forces the critical relation of `d` to be `C_d·d=a+b`. -/
theorem abNM (s : Sy a b d ra rb rd γ ε) (h : ¬(γ=1 ∧ ε=1)) (n : Int) : a+b≠n*d := by
  intro en
  obtain ⟨M,N,e1,e2,_⟩ := symLattice (x:=1) (y:=1) (z:=-n) s.ha s.hb s.hd s.ca s.cb s.cd s.e1 s.ed
    (by rw [Int.neg_mul]; omega)
  have := s.g0; have := s.e0
  by_cases g : γ=0
  · subst g; simp at e1; exact oneNotMul s.ra2 e1
  by_cases f : ε=0
  · subst f; simp at e2
    exact oneNotMul s.rb2 (show 1=(-M)*rb by rw [Int.neg_mul]; omega)
  exact critPair s.ha s.hb s.hd s.cd s.ed (by omega) (by omega) (by omega) n en

end P20.Herzog

namespace P20.NS
open P20.Herzog
variable (S : NS) {c k g a b d ra rb rd γ ε : Int}

theorem symMem (e : S.Ex119 c k g a b d) {v : Int} (h : Mem3 a b d v) : S.mem v :=
  S.memOfMem3 e.frame.hi.1 e.frame.hj.1 e.frame.hk.1 h

/-- A summand (in `S`) of a packet lies in `H`. -/
theorem xPart (e : S.Ex119 c k g a b d) {p : Int} (hp : S.ExternalNG g p) {w : Int}
    (hw : S.mem w) (hx : S.mem (S.F+c-p-w)) : Mem3 a b d w := by
  have f := e.frame
  have t := e.packet
  apply S.residualMem119 f hw
  · intro u
    exact (t.deletion p hp c f.ha (show S.mem (S.F+c-p-c) from S.via (S.add hx u) (by omega))).1 rfl
  · intro u
    exact (t.deletion p hp k f.hx (show S.mem (S.F+c-p-k) from S.via (S.add hx u) (by omega))).2.1 rfl

/-- A summand (in `S`) of the source level lies in `H`. -/
theorem kPart (e : S.Ex119 c k g a b d) {w : Int} (hw : S.mem w) (hk : S.mem (S.F+c-w)) :
    Mem3 a b d w :=
  S.residualMem119 e.frame hw (S.core119 e.packet hk).1 (S.core119 e.packet hk).2

/-- The deletion rule on coordinates. -/
theorem delStep (e : S.Ex119 c k g a b d) {p r u v : Int} (hp : S.ExternalNG g p) (hr : S.Atom r)
    (hu : S.F+c-p-r=u) (hv : p+r=v) (h : Mem3 a b d u) : Mem3 a b d v := by
  have use : S.Uses (S.F+c-p) r := by unfold Uses; rw [hu]; exact S.symMem e h
  obtain ⟨_,_,m,nc,nk,_⟩ := e.packet.deletion p hp r hr use
  rw [← hv]
  exact S.residualMem119 e.frame m nc nk

/-- Coordinates of an external and its packet. -/
theorem extOf (e : S.Ex119 c k g a b d) (s : Sy a b d ra rb rd γ ε) {i0 j0 κ : Int}
    (P : Par ra rb rd γ ε i0 j0 κ) (hK : S.F+c=i0*a+j0*b+κ*d) {p : Int} (hp : S.ExternalNG g p) :
    ∃ ip jp lp ix jx lx : Int, p=ip*a+jp*b+lp*d ∧ S.F+c-p=ix*a+jx*b+lx*d ∧
      ExtC ra rb rd γ ε i0 j0 κ ip jp lp ix jx lx := by
  have f := e.frame
  have t := e.packet
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  have := P.ra2; have := P.rb2; have := P.rd2; have := P.g0; have := P.g1; have := P.e0
  have := P.i0a; have := P.i0b; have := P.k0a; have := P.k0b; have := P.j0a
  obtain ⟨mX,posX,naX⟩ := t.packet p hp
  have mX3 : Mem3 a b d (S.F+c-p) := S.xPart e hp mX (by rw [show S.F+c-p-(S.F+c-p)=0 by omega]; exact S.zero)
  obtain ⟨x,y,z,hx,hy,hz,eX⟩ := mX3
  obtain ⟨ix,jx,lx,i1,i2,l1,l2,eX',pX⟩ := nfExists s x y z
  have xm := pX hx hy hz
  obtain ⟨ip,jp,lp,k1,k2,m1,m2,eP,_⟩ := nfExists s (i0-ix) (j0-jx) (κ-lx)
  have vX : S.F+c-p=ix*a+jx*b+lx*d := eX.trans eX'
  have vP : p=ip*a+jp*b+lp*d := by
    rw [← eP]; simp only [Int.sub_mul]; omega
  have z0 : (ix+ip-i0)*a+(jx+jp-j0)*b+(lx+lp-κ)*d=0 := by
    simp only [Int.add_mul,Int.sub_mul]; omega
  obtain ⟨M,N,eM,eN,eL⟩ := symLattice s.ha s.hb s.hd s.ca s.cb s.cd s.e1 s.ed z0
  have nN : (-N)*rd=lx+lp-κ := by rw [Int.neg_mul]; omega
  have Nr := mulRange3 (show 0<rd by omega) (r:=rd) (M:=-N) (by omega) (by omega)
  have sum : (lx+lp-κ=0 ∧ ((ix+ip-i0=0 ∧ jx+jp-j0=0) ∨ (ix+ip-i0=ra ∧ jx+jp-j0=-rb) ∨
          (ix+ip-i0=2*ra ∧ jx+jp-j0=-2*rb))) ∨
        (lx+lp-κ=rd ∧ ((ix+ip-i0=-γ ∧ jx+jp-j0=-ε) ∨ (ix+ip-i0=ra-γ ∧ jx+jp-j0=-rb-ε) ∨
          (ix+ip-i0=2*ra-γ ∧ jx+jp-j0=-2*rb-ε))) := by
    rcases Nr with h|h|h
    · have : N=0 := by omega
      subst this
      have Mr := mulRange3 (show 0<ra by omega) (r:=ra) (M:=M) (by omega) (by omega)
      rcases Mr with q|q|q <;> subst q <;> omega
    · have : N=-1 := by omega
      subst this
      have Mr := mulRange3 (show 0<ra by omega) (r:=ra) (M:=M) (by omega) (by omega)
      rcases Mr with q|q|q <;> subst q <;> omega
    · exfalso; have : N=-2 := by omega
      subst this; omega
  have gap : jp≤-1 := by
    apply Classical.byContradiction; intro h
    apply hp.1.1.1
    rw [vP]; exact S.symMem e ((hcNorm s k1 k2 m1 m2).mpr (by omega))
  refine ⟨ip,jp,lp,ix,jx,lx,vP,vX,⟨⟨k1,k2,m1,m2⟩,⟨i1,i2,l1,l2⟩,sum,gap,xm,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro j1
    have h1 := (evB s (y:=jx) i1 i2 l1 l2).mpr j1
    have := S.delStep e hp hb (u:=ix*a+(jx-1)*b+lx*d) (v:=ip*a+(jp+1)*b+lp*d)
      (by rw [vX]; simp only [Int.sub_mul,Int.one_mul]; omega)
      (by rw [vP]; simp only [Int.add_mul,Int.one_mul]; omega) h1
    exact (evPB s k1 k2 m1 m2).mp this
  · intro pre
    have h1 := (evA s (y:=jx) i1 i2 l1 l2).mpr (by omega)
    have := S.delStep e hp ha (u:=(ix-1)*a+jx*b+lx*d) (v:=(ip+1)*a+jp*b+lp*d)
      (by rw [vX]; simp only [Int.sub_mul,Int.one_mul]; omega)
      (by rw [vP]; simp only [Int.add_mul,Int.one_mul]; omega) h1
    have := (evPA s k1 k2 m1 m2).mp this
    omega
  · intro pre
    have h1 := (evD s (y:=jx) i1 i2 l1 l2).mpr (by omega)
    have := S.delStep e hp hd (u:=ix*a+jx*b+(lx-1)*d) (v:=ip*a+jp*b+(lp+1)*d)
      (by rw [vX]; simp only [Int.sub_mul,Int.one_mul]; omega)
      (by rw [vP]; simp only [Int.add_mul,Int.one_mul]; omega) h1
    have := (evPD s k1 k2 m1 m2).mp this
    omega
  · rintro ⟨h1,h2,h3⟩
    subst h1 h2 h3; simp at vX; omega
  · rintro ⟨h1,h2,h3⟩
    subst h1 h2 h3; simp at vX; exact naX (by rw [vX]; exact ha)
  · rintro ⟨h1,h2,h3⟩
    subst h1 h2 h3; simp at vX; exact naX (by rw [vX]; exact hb)
  · rintro ⟨h1,h2,h3⟩
    subst h1 h2 h3; simp at vX; exact naX (by rw [vX]; exact hd)

/-- PF returns that add up to the source level force the deletion premise (CORE). -/
theorem crossC (e : S.Ex119 c k g a b d) (s : Sy a b d ra rb rd γ ε) {i0 j0 κ : Int}
    (hK : S.F+c=i0*a+j0*b+κ*d) {p q : Int} (hp : S.ExternalNG g p) (hq : S.ExternalNG g q)
    {ip jp lp ix jx lx iq jq lq : Int} (vp : p=ip*a+jp*b+lp*d) (vx : S.F+c-p=ix*a+jx*b+lx*d)
    (vq : q=iq*a+jq*b+lq*d) {r w : Int} (hr : S.Atom r) (hw : S.Atom w)
    {r1 r2 r3 w1 w2 w3 : Int} (vr : r=r1*a+r2*b+r3*d) (vw : w=w1*a+w2*b+w3*d)
    (M N : Int) (h1 : ip+iq+r1+w1-i0=M*ra+N*γ) (h2 : jp+jq+r2+w2-j0=-(M*rb)+N*ε)
    (h3 : lp+lq+r3+w3-κ=-(N*rd)) : Hc a b d (ix-r1) (jx-r2) (lx-r3) := by
  have z := latVal s M N
  rw [← h1,← h2,← h3] at z
  simp only [Int.add_mul,Int.sub_mul] at z
  have sum : p+r+(q+w)=S.F+c := by rw [vp,vq,vr,vw,hK]; omega
  have m : S.mem (q+w) := hq.1.1.2 w hw.1 hw.2.1
  have m' : S.mem (S.F+c-p-r) := by rw [show S.F+c-p-r=q+w by omega]; exact m
  have := S.xPart e hp m' (by rw [show S.F+c-p-(S.F+c-p-r)=r by omega]; exact hr.1)
  unfold Hc
  rw [show (ix-r1)*a+(jx-r2)*b+(lx-r3)*d=S.F+c-p-r by simp only [Int.sub_mul]; omega]
  exact this

/-- A residual pair sum that avoids both core atoms is rigid unless it is a
multiple of the third residual atom. -/
theorem pairR (e : S.Ex119 c k g a b d) {x y z : Int}
    (perm : (x=a ∧ y=b ∧ z=d) ∨ (x=a ∧ y=d ∧ z=b) ∨ (x=b ∧ y=d ∧ z=a))
    (nc : ¬ S.Uses (x+y) c) (nk : ¬ S.Uses (x+y) k) (nm : ∀ n : Int, x+y≠n*z) : S.RigidNG x y := by
  have f := e.frame
  have nd := f.nd
  simp at nd
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  rcases perm with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩ <;> subst h1 h2 h3
  · exact S.pairRigid119 ha hb hd (fun w hw => by have := f.gen w hw; omega)
      (by omega) (by omega) (by omega) nc nk (fun n => nm n)
  · exact S.pairRigid119 ha hd hb (fun w hw => by have := f.gen w hw; omega)
      (by omega) (by omega) (by omega) nc nk (fun n => nm n)
  · exact S.pairRigid119 hb hd ha (fun w hw => by have := f.gen w hw; omega)
      (by omega) (by omega) (by omega) nc nk (fun n => nm n)

/-- A pair sum dividing a packet avoids the core. -/
theorem xFree (e : S.Ex119 c k g a b d) {p x y : Int} (hp : S.ExternalNG g p)
    (hw : S.mem (S.F+c-p-(x+y))) : ¬ S.Uses (x+y) c ∧ ¬ S.Uses (x+y) k := by
  have f := e.frame
  constructor
  · intro u
    exact (e.packet.deletion p hp c f.ha (show S.mem (S.F+c-p-c) from S.via (S.add hw u) (by omega))).1 rfl
  · intro u
    exact (e.packet.deletion p hp k f.hx (show S.mem (S.F+c-p-k) from S.via (S.add hw u) (by omega))).2.1 rfl

theorem kR (e : S.Ex119 c k g a b d) {x y z u v w : Int}
    (perm : (x=a ∧ y=b ∧ z=d) ∨ (x=a ∧ y=d ∧ z=b) ∨ (x=b ∧ y=d ∧ z=a))
    (hu : 0≤u) (hv : 0≤v) (hw : 0≤w) (h : S.F+c-(x+y)=u*a+v*b+w*d) (nm : ∀ n : Int, x+y≠n*z) :
    S.RigidNG x y := by
  have m := S.symMem e ⟨u,v,w,hu,hv,hw,h⟩
  exact S.pairR e perm (S.core119 e.packet m).1 (S.core119 e.packet m).2 nm

theorem xR (e : S.Ex119 c k g a b d) {p x y z u v w : Int} (hp : S.ExternalNG g p)
    (perm : (x=a ∧ y=b ∧ z=d) ∨ (x=a ∧ y=d ∧ z=b) ∨ (x=b ∧ y=d ∧ z=a))
    (hu : 0≤u) (hv : 0≤v) (hw : 0≤w) (h : S.F+c-p-(x+y)=u*a+v*b+w*d) (nm : ∀ n : Int, x+y≠n*z) :
    S.RigidNG x y := by
  have m := S.symMem e ⟨u,v,w,hu,hv,hw,h⟩
  exact S.pairR e perm (S.xFree e hp m).1 (S.xFree e hp m).2 nm

section closers
variable {i0 j0 κ p1 p2 p3 p4 ip1 jp1 lp1 ix1 jx1 lx1 ip2 jp2 lp2 ix2 jx2 lx2
  ip3 jp3 lp3 ix3 jx3 lx3 ip4 jp4 lp4 ix4 jx4 lx4 : Int}

/-- Configuration A in `S`. -/
theorem closeA (e : S.Ex119 c k g a b d) (s : Sy a b d ra rb rd γ ε)
    (P : Par ra rb rd γ ε i0 j0 κ) (hK : S.F+c=i0*a+j0*b+κ*d)
    (hp1 : S.ExternalNG g p1) (vp1 : p1=ip1*a+jp1*b+lp1*d) (vx1 : S.F+c-p1=ix1*a+jx1*b+lx1*d)
    (h1 : ExtC ra rb rd γ ε i0 j0 κ ip1 jp1 lp1 ix1 jx1 lx1) (s1 : S1 ra i0 κ ip1 lp1 ix1 lx1 jx1 jp1 j0 rb)
    (hp3 : S.ExternalNG g p3) (vp3 : p3=ip3*a+jp3*b+lp3*d) (vx3 : S.F+c-p3=ix3*a+jx3*b+lx3*d)
    (h3 : ExtC ra rb rd γ ε i0 j0 κ ip3 jp3 lp3 ix3 jx3 lx3) (s3 : S3 i0 j0 κ ip3 jp3 lp3 ix3 jx3 lx3)
    (hp4 : S.ExternalNG g p4) (vp4 : p4=ip4*a+jp4*b+lp4*d)
    (h4 : ExtC ra rb rd γ ε i0 j0 κ ip4 jp4 lp4 ix4 jx4 lx4) (s4 : S4 rd κ lp4 ix4 lx4) : False := by
  have f := e.frame
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  obtain ⟨y1,y2,y3,y4⟩ := h1.rx
  obtain ⟨z1,z2,z3,z4⟩ := h3.rx
  obtain ⟨I,J,K1,G⟩ := configA P h1 s1 h3 s3 h4 s4
    (fun M N e1 e2 e3 => by
      have hc := S.crossC e s hK hp3 hp1 vp3 vx3 vp1 ha hb (r1:=1) (r2:=0) (r3:=0) (w1:=0) (w2:=1)
        (w3:=0) (by simp) (by simp) M N (by omega) (by omega) (by omega)
      have := (evA s z1 z2 z3 z4).mp (by simpa using hc)
      omega)
    (fun M N e1 e2 e3 => by
      have hc := S.crossC e s hK hp1 hp4 vp1 vx1 vp4 hd ha (r1:=0) (r2:=0) (r3:=1) (w1:=1) (w2:=0)
        (w3:=0) (by simp) (by simp) M N (by omega) (by omega) (by omega)
      have := (evD s y1 y2 y3 y4).mp (by simpa using hc)
      unfold DP; omega)
  have := P.k0a
  exact S.exchangeRigid119 e
    (S.kR e (.inl ⟨rfl,rfl,rfl⟩) (u:=i0-1) (v:=j0-1) (w:=κ) (by omega) (by omega) (by omega)
      (by rw [hK]; simp only [Int.sub_mul,Int.one_mul]; omega) (abNM s G))
    (S.kR e (.inr (.inl ⟨rfl,rfl,rfl⟩)) (u:=i0-1) (v:=j0) (w:=κ-1) (by omega) (by omega) (by omega)
      (by rw [hK]; simp only [Int.sub_mul,Int.one_mul]; omega) (adNM s))
    (S.kR e (.inr (.inr ⟨rfl,rfl,rfl⟩)) (u:=i0) (v:=j0-1) (w:=κ-1) (by omega) (by omega) (by omega)
      (by rw [hK]; simp only [Int.sub_mul,Int.one_mul]; omega) (bdNM s))

/-- Configuration B in `S`. -/
theorem closeB (e : S.Ex119 c k g a b d) (s : Sy a b d ra rb rd γ ε)
    (P : Par ra rb rd γ ε i0 j0 κ) (hK : S.F+c=i0*a+j0*b+κ*d)
    (hp1 : S.ExternalNG g p1) (vp1 : p1=ip1*a+jp1*b+lp1*d)
    (h1 : ExtC ra rb rd γ ε i0 j0 κ ip1 jp1 lp1 ix1 jx1 lx1) (s1 : S1 ra i0 κ ip1 lp1 ix1 lx1 jx1 jp1 j0 rb)
    (hp2 : S.ExternalNG g p2) (vp2 : p2=ip2*a+jp2*b+lp2*d)
    (h2 : ExtC ra rb rd γ ε i0 j0 κ ip2 jp2 lp2 ix2 jx2 lx2) (s2 : S2 ra rd κ ip2 lp2 ix2 lx2)
    (hp3 : S.ExternalNG g p3) (vp3 : p3=ip3*a+jp3*b+lp3*d) (vx3 : S.F+c-p3=ix3*a+jx3*b+lx3*d)
    (h3 : ExtC ra rb rd γ ε i0 j0 κ ip3 jp3 lp3 ix3 jx3 lx3) (s3 : S3 i0 j0 κ ip3 jp3 lp3 ix3 jx3 lx3) :
    False := by
  have f := e.frame
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  obtain ⟨z1,z2,z3,z4⟩ := h3.rx
  obtain ⟨I,J,K1,G⟩ := configB P h1 s1 h2 s2 h3 s3
    (fun M N e1 e2 e3 => by
      have hc := S.crossC e s hK hp3 hp1 vp3 vx3 vp1 ha hb (r1:=1) (r2:=0) (r3:=0) (w1:=0) (w2:=1)
        (w3:=0) (by simp) (by simp) M N (by omega) (by omega) (by omega)
      have := (evA s z1 z2 z3 z4).mp (by simpa using hc)
      omega)
    (fun M N e1 e2 e3 => by
      have hc := S.crossC e s hK hp3 hp2 vp3 vx3 vp2 hd hb (r1:=0) (r2:=0) (r3:=1) (w1:=0) (w2:=1)
        (w3:=0) (by simp) (by simp) M N (by omega) (by omega) (by omega)
      have := (evD s z1 z2 z3 z4).mp (by simpa using hc)
      unfold DP; omega)
  have := P.k0a
  exact S.exchangeRigid119 e
    (S.kR e (.inl ⟨rfl,rfl,rfl⟩) (u:=i0-1) (v:=j0-1) (w:=κ) (by omega) (by omega) (by omega)
      (by rw [hK]; simp only [Int.sub_mul,Int.one_mul]; omega) (abNM s G))
    (S.kR e (.inr (.inl ⟨rfl,rfl,rfl⟩)) (u:=i0-1) (v:=j0) (w:=κ-1) (by omega) (by omega) (by omega)
      (by rw [hK]; simp only [Int.sub_mul,Int.one_mul]; omega) (adNM s))
    (S.kR e (.inr (.inr ⟨rfl,rfl,rfl⟩)) (u:=i0) (v:=j0-1) (w:=κ-1) (by omega) (by omega) (by omega)
      (by rw [hK]; simp only [Int.sub_mul,Int.one_mul]; omega) (bdNM s))

/-- Configuration C in `S`. -/
theorem closeC (e : S.Ex119 c k g a b d) (s : Sy a b d ra rb rd γ ε)
    (P : Par ra rb rd γ ε i0 j0 κ) (hK : S.F+c=i0*a+j0*b+κ*d)
    (hp1 : S.ExternalNG g p1) (vp1 : p1=ip1*a+jp1*b+lp1*d) (vx1 : S.F+c-p1=ix1*a+jx1*b+lx1*d)
    (h1 : ExtC ra rb rd γ ε i0 j0 κ ip1 jp1 lp1 ix1 jx1 lx1) (s1 : S1 ra i0 κ ip1 lp1 ix1 lx1 jx1 jp1 j0 rb)
    (hp2 : S.ExternalNG g p2) (vx2 : S.F+c-p2=ix2*a+jx2*b+lx2*d)
    (h2 : ExtC ra rb rd γ ε i0 j0 κ ip2 jp2 lp2 ix2 jx2 lx2) (s2 : S2 ra rd κ ip2 lp2 ix2 lx2)
    (hp4 : S.ExternalNG g p4) (vp4 : p4=ip4*a+jp4*b+lp4*d) (vx4 : S.F+c-p4=ix4*a+jx4*b+lx4*d)
    (h4 : ExtC ra rb rd γ ε i0 j0 κ ip4 jp4 lp4 ix4 jx4 lx4) (s4 : S4 rd κ lp4 ix4 lx4) : False := by
  have f := e.frame
  have nd := f.nd
  simp at nd
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  obtain ⟨y1,y2,y3,y4⟩ := h1.rx
  have xm2 := h2.xm; have xm4 := h4.xm
  obtain ⟨AB,BD⟩ := configC P h1 s1 h2 s2 h4 s4
    (fun M N e1 e2 e3 => by
      have hc := S.crossC e s hK hp1 hp4 vp1 vx1 vp4 hd ha (r1:=0) (r2:=0) (r3:=1) (w1:=1) (w2:=0)
        (w3:=0) (by simp) (by simp) M N (by omega) (by omega) (by omega)
      have := (evD s y1 y2 y3 y4).mp (by simpa using hc)
      unfold DP; omega)
  have := P.k0a; have := P.i0a; have := P.j0a
  unfold S1 at s1; unfold S2 at s2; unfold S4 at s4
  have s1a := s1.1
  have ad := S.xR e hp2 (.inr (.inl ⟨rfl,rfl,rfl⟩)) (u:=ix2-1) (v:=jx2) (w:=κ) (by omega) xm2
    (by omega) (by rw [vx2,s2.2.1]; simp only [Int.sub_mul,Int.add_mul,Int.one_mul]; omega) (adNM s)
  have ab : S.RigidNG a b := by
    rcases AB with ⟨j1,ndp⟩|⟨I,J,G⟩
    · refine S.faceRigid119 e.packet f.ha f.hx ha hb hd (fun w hw => by have := f.gen w hw; omega)
        (by omega) (by omega) (by omega) hp1 (i:=ix1) (j:=jx1)
        (by rw [vx1,s1.2.1]; simp) (by omega) j1 ?_
      intro u
      have m := S.xPart e hp1 u (by rw [show S.F+c-p1-(S.F+c-p1-d)=d by omega]; exact hd.1)
      have hc : Hc a b d ix1 jx1 (lx1-1) := by
        unfold Hc
        rw [show ix1*a+jx1*b+(lx1-1)*d=S.F+c-p1-d by rw [vx1]; simp only [Int.sub_mul,Int.one_mul]; omega]
        exact m
      have := (evD s y1 y2 y3 y4).mp hc
      exact ndp (by unfold DP; omega)
    · exact S.kR e (.inl ⟨rfl,rfl,rfl⟩) (u:=i0-1) (v:=j0-1) (w:=κ) (by omega) (by omega) (by omega)
        (by rw [hK]; simp only [Int.sub_mul,Int.one_mul]; omega) (abNM s G)
  have bd : S.RigidNG b d := by
    rcases BD with j4|⟨J,K1⟩
    · exact S.xR e hp4 (.inr (.inr ⟨rfl,rfl,rfl⟩)) (u:=0) (v:=jx4-1) (w:=κ) (by omega) (by omega)
        (by omega) (by rw [vx4,s4.1,s4.2.1]; simp only [Int.sub_mul,Int.add_mul,Int.one_mul]; omega)
        (bdNM s)
    · exact S.kR e (.inr (.inr ⟨rfl,rfl,rfl⟩)) (u:=i0) (v:=j0-1) (w:=κ-1) (by omega) (by omega)
        (by omega) (by rw [hK]; simp only [Int.sub_mul,Int.one_mul]; omega) (bdNM s)
  exact S.exchangeRigid119 e ab ad bd

/-- Configuration D in `S`. -/
theorem closeD (e : S.Ex119 c k g a b d) (s : Sy a b d ra rb rd γ ε)
    (P : Par ra rb rd γ ε i0 j0 κ) (hK : S.F+c=i0*a+j0*b+κ*d)
    (hp2 : S.ExternalNG g p2) (vp2 : p2=ip2*a+jp2*b+lp2*d) (vx2 : S.F+c-p2=ix2*a+jx2*b+lx2*d)
    (h2 : ExtC ra rb rd γ ε i0 j0 κ ip2 jp2 lp2 ix2 jx2 lx2) (s2 : S2 ra rd κ ip2 lp2 ix2 lx2)
    (hp3 : S.ExternalNG g p3) (vp3 : p3=ip3*a+jp3*b+lp3*d) (vx3 : S.F+c-p3=ix3*a+jx3*b+lx3*d)
    (h3 : ExtC ra rb rd γ ε i0 j0 κ ip3 jp3 lp3 ix3 jx3 lx3) (s3 : S3 i0 j0 κ ip3 jp3 lp3 ix3 jx3 lx3)
    (hp4 : S.ExternalNG g p4) (vx4 : S.F+c-p4=ix4*a+jx4*b+lx4*d)
    (h4 : ExtC ra rb rd γ ε i0 j0 κ ip4 jp4 lp4 ix4 jx4 lx4) (s4 : S4 rd κ lp4 ix4 lx4) : False := by
  have f := e.frame
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  obtain ⟨z1,z2,z3,z4⟩ := h3.rx
  have xm2 := h2.xm; have xm4 := h4.xm
  obtain ⟨I,J,G,BD⟩ := configD P h2 s2 h3 s3 h4 s4
    (fun M N e1 e2 e3 => by
      have hc := S.crossC e s hK hp3 hp2 vp3 vx3 vp2 hd hb (r1:=0) (r2:=0) (r3:=1) (w1:=0) (w2:=1)
        (w3:=0) (by simp) (by simp) M N (by omega) (by omega) (by omega)
      have := (evD s z1 z2 z3 z4).mp (by simpa using hc)
      unfold DP; omega)
  have := P.k0a; have := P.i0a; have := P.j0a
  unfold S2 at s2; unfold S4 at s4
  have ad := S.xR e hp2 (.inr (.inl ⟨rfl,rfl,rfl⟩)) (u:=ix2-1) (v:=jx2) (w:=κ) (by omega) xm2
    (by omega) (by rw [vx2,s2.2.1]; simp only [Int.sub_mul,Int.add_mul,Int.one_mul]; omega) (adNM s)
  have ab := S.kR e (.inl ⟨rfl,rfl,rfl⟩) (u:=i0-1) (v:=j0-1) (w:=κ) (by omega) (by omega) (by omega)
    (by rw [hK]; simp only [Int.sub_mul,Int.one_mul]; omega) (abNM s G)
  have bd : S.RigidNG b d := by
    rcases BD with j4|⟨J,K1⟩
    · exact S.xR e hp4 (.inr (.inr ⟨rfl,rfl,rfl⟩)) (u:=0) (v:=jx4-1) (w:=κ) (by omega) (by omega)
        (by omega) (by rw [vx4,s4.1,s4.2.1]; simp only [Int.sub_mul,Int.add_mul,Int.one_mul]; omega)
        (bdNM s)
    · exact S.kR e (.inr (.inr ⟨rfl,rfl,rfl⟩)) (u:=i0) (v:=j0-1) (w:=κ-1) (by omega) (by omega)
        (by omega) (by rw [hK]; simp only [Int.sub_mul,Int.one_mul]; omega) (bdNM s)
  exact S.exchangeRigid119 e ab ad bd

end closers

/-- The symmetric residual case of the exchange setting is contradictory. -/
theorem symClose119 (e : S.Ex119 c k g a b d) (s : Sy a b d ra rb rd γ ε) : False := by
  have f := e.frame
  have t := e.packet
  have Km := S.lastPF.2 _ t.left.1 t.left.2.1
  have K3 : Mem3 a b d (S.F+c) := S.kPart e Km (by rw [show S.F+c-(S.F+c)=0 by omega]; exact S.zero)
  obtain ⟨x,y,z,hx,hy,hz,eK⟩ := K3
  obtain ⟨i0,j0,κ,i1,i2,l1,l2,eK',pK⟩ := nfExists s x y z
  have hK : S.F+c=i0*a+j0*b+κ*d := eK.trans eK'
  have P : Par ra rb rd γ ε i0 j0 κ := ⟨s.ra2,s.rb2,s.rd2,s.g0,s.g1,s.e0,i1,i2,l1,l2,pK hx hy hz⟩
  obtain ⟨p,q,r,hp,hq,hr,pq,pr,qr⟩ := e.outs
  obtain ⟨ip,jp,lp,ix,jx,lx,vp,vx,h⟩ := S.extOf e s P hK hp
  obtain ⟨iq,jq,lq,iy,jy,ly,vq,vy,h'⟩ := S.extOf e s P hK hq
  obtain ⟨ir,jr,lr,iz,jz,lz,vr,vz,h''⟩ := S.extOf e s P hK hr
  have E : ∀ {u v iu ju lu iv jv lv : Int}, u=iu*a+ju*b+lu*d → v=iv*a+jv*b+lv*d →
      iu=iv ∧ ju=jv ∧ lu=lv → u=v := by
    intro u v iu ju lu iv jv lv h1 h2 h3
    rw [h1,h2,h3.1,h3.2.1,h3.2.2]
  rcases slot P h with A|A|A|A <;> rcases slot P h' with B|B|B|B <;>
    rcases slot P h'' with C|C|C|C
  all_goals first
    | exact pq (E vp vq (sameSlot P h h' (.inl ⟨A,B⟩)))
    | exact pq (E vp vq (sameSlot P h h' (.inr (.inl ⟨A,B⟩))))
    | exact pq (E vp vq (sameSlot P h h' (.inr (.inr (.inl ⟨A,B⟩)))))
    | exact pq (E vp vq (sameSlot P h h' (.inr (.inr (.inr ⟨A,B⟩)))))
    | exact pr (E vp vr (sameSlot P h h'' (.inl ⟨A,C⟩)))
    | exact pr (E vp vr (sameSlot P h h'' (.inr (.inl ⟨A,C⟩))))
    | exact pr (E vp vr (sameSlot P h h'' (.inr (.inr (.inl ⟨A,C⟩)))))
    | exact pr (E vp vr (sameSlot P h h'' (.inr (.inr (.inr ⟨A,C⟩)))))
    | exact qr (E vq vr (sameSlot P h' h'' (.inl ⟨B,C⟩)))
    | exact qr (E vq vr (sameSlot P h' h'' (.inr (.inl ⟨B,C⟩))))
    | exact qr (E vq vr (sameSlot P h' h'' (.inr (.inr (.inl ⟨B,C⟩)))))
    | exact qr (E vq vr (sameSlot P h' h'' (.inr (.inr (.inr ⟨B,C⟩)))))
    | exact S.closeA e s P hK hp vp vx h A hq vq vy h' B hr vr h'' C
    | exact S.closeB e s P hK hp vp h A hq vq h' B hr vr vz h'' C
    | exact S.closeC e s P hK hp vp vx h A hq vy h' B hr vr vz h'' C
    | exact S.closeD e s P hK hp vp vx h A hq vq vy h' B hr vz h'' C
    | exact S.closeA e s P hK hp vp vx h A hr vr vz h'' C hq vq h' B
    | exact S.closeB e s P hK hp vp h A hr vr h'' C hq vq vy h' B
    | exact S.closeC e s P hK hp vp vx h A hr vz h'' C hq vq vy h' B
    | exact S.closeD e s P hK hp vp vx h A hr vr vz h'' C hq vy h' B
    | exact S.closeA e s P hK hq vq vy h' B hp vp vx h A hr vr h'' C
    | exact S.closeB e s P hK hq vq h' B hp vp h A hr vr vz h'' C
    | exact S.closeC e s P hK hq vq vy h' B hp vx h A hr vr vz h'' C
    | exact S.closeD e s P hK hq vq vy h' B hp vp vx h A hr vz h'' C
    | exact S.closeA e s P hK hq vq vy h' B hr vr vz h'' C hp vp h A
    | exact S.closeB e s P hK hq vq h' B hr vr h'' C hp vp vx h A
    | exact S.closeC e s P hK hq vq vy h' B hr vz h'' C hp vp vx h A
    | exact S.closeD e s P hK hq vq vy h' B hr vr vz h'' C hp vx h A
    | exact S.closeA e s P hK hr vr vz h'' C hp vp vx h A hq vq h' B
    | exact S.closeB e s P hK hr vr h'' C hp vp h A hq vq vy h' B
    | exact S.closeC e s P hK hr vr vz h'' C hp vx h A hq vq vy h' B
    | exact S.closeD e s P hK hr vr vz h'' C hp vp vx h A hq vy h' B
    | exact S.closeA e s P hK hr vr vz h'' C hq vq vy h' B hp vp h A
    | exact S.closeB e s P hK hr vr h'' C hq vq h' B hp vp vx h A
    | exact S.closeC e s P hK hr vr vz h'' C hq vy h' B hp vp vx h A
    | exact S.closeD e s P hK hr vr vz h'' C hq vq vy h' B hp vx h A

end P20.NS
