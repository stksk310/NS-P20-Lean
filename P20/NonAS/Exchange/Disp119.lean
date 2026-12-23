module

public import P20.NonAS.Exchange.End119

@[expose] public section

namespace P20.Herzog

/-- Nonsymmetric Herzog data for the ordered residual triple `(a,b,d)`. -/
def Hz (a b d : Int) : Prop := ∃ ra rb rd x1 y1 x2 y2 x3 y3 : Int,
  Crit a b d ra ∧ Crit b a d rb ∧ Crit d a b rd ∧
  0<x1 ∧ 0<y1 ∧ 0<x2 ∧ 0<y2 ∧ 0<x3 ∧ 0<y3 ∧
  ra*a=x1*b+y1*d ∧ rb*b=x2*a+y2*d ∧ rd*d=x3*a+y3*b

theorem hzSwap {a b d : Int} (h : Hz a b d) : Hz a d b := by
  obtain ⟨ra,rb,rd,x1,y1,x2,y2,x3,y3,ca,cb,cd,p1,q1,p2,q2,p3,q3,e1,e2,e3⟩ := h
  exact ⟨ra,rd,rb,y1,x1,x3,y3,x2,y2,critSwap ca,cd,cb,q1,p1,p3,q3,p2,q2,by omega,e3,e2⟩

theorem hzRot {a b d : Int} (h : Hz a b d) : Hz b d a := by
  obtain ⟨ra,rb,rd,x1,y1,x2,y2,x3,y3,ca,cb,cd,p1,q1,p2,q2,p3,q3,e1,e2,e3⟩ := h
  exact ⟨rb,rd,ra,y2,x2,y3,x3,x1,y1,critSwap cb,critSwap cd,ca,q2,p2,q3,p3,p1,q1,
    by omega,by omega,e1⟩

/-- A two-axis element of `⟨x,y,z⟩` that avoids `z` has a mixed factorization. -/
theorem mixedOf {x y z rx ry X1 Y1 X2 Y2 v : Int} (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (cx : Crit x y z rx) (cy : Crit y x z ry) (ex : rx*x=X1*y+Y1*z) (ey : ry*y=X2*x+Y2*z)
    (pX1 : 0≤X1) (qY1 : 0<Y1) (pX2 : 0≤X2) (qY2 : 0<Y2)
    (mv : Mem3 x y z v) (ux : Mem3 x y z (v-x)) (uy : Mem3 x y z (v-y))
    (nz : ¬ Mem3 x y z (v-z)) : ∃ i j : Int, 1≤i ∧ 1≤j ∧ v=i*x+j*y := by
  obtain ⟨i,j,l,hi,hj,hl,ev⟩ := mv
  have l0 : l=0 := by
    apply Classical.byContradiction; intro h; apply nz
    exact ⟨i,j,l-1,hi,hj,by omega,by rw [Int.sub_mul]; omega⟩
  subst l0
  simp at ev
  have big : ∀ {s t n r A B : Int}, 0<s → 0<t → Crit s t z r → r*s=A*t+B*z → 0≤A → 0<B →
      0≤n → Mem3 x y z (n*s-t) → (∀ m, 0≤m → Mem3 x y z (m*s-t) → ∃ i' l', 0≤i' ∧ 0≤l' ∧ ∃ j', 0≤j' ∧ m*s-t=i'*t+j'*s+l'*z) →
      r ≤ n := by
    intro s t n r A B hs ht cs es hA hB hn mn conv
    obtain ⟨i',l',hi',hl',j',hj',e'⟩ := conv n hn mn
    have jn : j'<n := by
      apply Classical.byContradiction; intro h
      have := Int.mul_le_mul_of_nonneg_right (show n ≤ j' by omega) (Int.le_of_lt hs)
      have := Int.mul_nonneg hi' (Int.le_of_lt ht)
      have := Int.mul_nonneg hl' (Int.le_of_lt hz)
      omega
    apply Classical.byContradiction; intro h
    exact cs.2.2 (n-j') (by omega) (by omega)
      ⟨i'+1,l',by omega,hl',by rw [Int.sub_mul,Int.add_mul]; omega⟩
  by_cases i1 : 1≤i <;> by_cases j1 : 1≤j
  · exact ⟨i,j,i1,j1,ev⟩
  · -- v = i x : the x-coefficient reaches the critical index, so v uses z
    have j0 : j=0 := by omega
    subst j0; simp at ev
    have r : rx ≤ i := big hx hy cx ex pX1 qY1 hi (by rw [← ev]; exact uy)
      (fun m _ h => by
        obtain ⟨a',b',c',ha',hb',hc',e'⟩ := h
        exact ⟨b',c',hb',hc',a',ha',by omega⟩)
    exfalso; apply nz
    exact ⟨i-rx,X1,Y1-1,by omega,pX1,by omega,by
      simp only [Int.sub_mul,Int.one_mul]; omega⟩
  · have i0 : i=0 := by omega
    subst i0; simp at ev
    have r : ry ≤ j := big hy hx cy ey pX2 qY2 hj (by rw [← ev]; exact ux)
      (fun m _ h => by
        obtain ⟨a',b',c',ha',hb',hc',e'⟩ := h
        exact ⟨a',c',ha',hc',b',hb',by omega⟩)
    exfalso; apply nz
    exact ⟨X2,j-ry,Y2-1,pX2,by omega,by omega,by
      simp only [Int.sub_mul,Int.one_mul]; omega⟩
  · exfalso
    have i0 : i=0 := by omega
    have j0 : j=0 := by omega
    subst i0 j0; simp at ev
    obtain ⟨a',b',c',ha',hb',hc',e'⟩ := ux
    have := Int.mul_nonneg ha' (Int.le_of_lt hx)
    have := Int.mul_nonneg hb' (Int.le_of_lt hy)
    have := Int.mul_nonneg hc' (Int.le_of_lt hz)
    omega

end P20.Herzog

namespace P20.NS
open P20.Herzog
variable (S : NS) {c k g a b d : Int}

/-- A mixed packet on the face `x,y` avoiding `z`. -/
def Mx (c p x y z : Int) : Prop :=
  ∃ i j : Int, 1≤i ∧ 1≤j ∧ S.F+c-p=i*x+j*y ∧ ¬ S.Uses (S.F+c-p) z

theorem mem3Perm {x y z v : Int} (h : Mem3 x y z v) :
    Mem3 x z y v ∧ Mem3 y x z v ∧ Mem3 y z x v ∧ Mem3 z x y v ∧ Mem3 z y x v := by
  obtain ⟨i,j,l,hi,hj,hl,e⟩ := h
  exact ⟨⟨i,l,j,hi,hl,hj,by omega⟩,⟨j,i,l,hj,hi,hl,by omega⟩,⟨j,l,i,hj,hl,hi,by omega⟩,
    ⟨l,i,j,hl,hi,hj,by omega⟩,⟨l,j,i,hl,hj,hi,by omega⟩⟩

/-- Every external packet is a singleton, a mixed face packet, or uses all
three residual atoms (nonsymmetric residual data). -/
theorem classify119 (e : S.Ex119 c k g a b d) (hz : Hz a b d) {p : Int}
    (hp : S.ExternalNG g p) :
    S.Single (S.F+c-p) a ∨ S.Single (S.F+c-p) b ∨ S.Single (S.F+c-p) d ∨
    S.Mx c p a b d ∨ S.Mx c p a d b ∨ S.Mx c p b d a ∨
    (S.Uses (S.F+c-p) a ∧ S.Uses (S.F+c-p) b ∧ S.Uses (S.F+c-p) d) := by
  obtain ⟨ra,rb,rd,x1,y1,x2,y2,x3,y3,ca,cb,cd,p1,q1,p2,q2,p3,q3,e1,e2,e3⟩ := hz
  have f := e.frame
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  have t := e.packet
  have xr := t.packet p hp
  have del := t.deletion p hp
  have cv : ∀ w, S.Atom w → w=a ∨ w=b ∨ w=d ∨ w=c ∨ w=k := fun z hz => by
    have := f.gen z hz; omega
  have nc : ¬ S.Uses (S.F+c-p) c := fun u => (del c f.ha u).1 rfl
  have nk : ¬ S.Uses (S.F+c-p) k := fun u => (del k f.hx u).2.1 rfl
  have res : ∀ {w : Int}, S.mem w → S.mem (S.F+c-p-w) → Mem3 a b d (S.F+c-p-w) := by
    intro w sw hw
    apply S.residualMem119 f hw
    · intro u; exact nc (S.via (S.add u sw) (by omega))
    · intro u; exact nk (S.via (S.add u sw) (by omega))
  have mX : Mem3 a b d (S.F+c-p) := S.residualMem119 f xr.1 nc nk
  have notM : ∀ {w : Int}, ¬ S.Uses (S.F+c-p) w → ¬ Mem3 a b d (S.F+c-p-w) :=
    fun h m => h (S.memOfMem3 ha.1 hb.1 hd.1 m)
  have only : ∀ {z : Int}, S.Atom z → S.Uses (S.F+c-p) z → z=a ∨ z=b ∨ z=d := by
    intro z hz uz
    rcases cv z hz with h|h|h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact (nc (h ▸ uz)).elim
    · exact (nk (h ▸ uz)).elim
  by_cases ua : S.Uses (S.F+c-p) a <;> by_cases ub : S.Uses (S.F+c-p) b <;>
    by_cases ud : S.Uses (S.F+c-p) d
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨ua,ub,ud⟩)))))
  · obtain ⟨i,j,i1,j1,ev⟩ := mixedOf ha.2.1 hb.2.1 hd.2.1 ca cb e1 e2 (by omega) q1 (by omega) q2
      mX (res ha.1 ua) (res hb.1 ub) (notM ud)
    exact .inr (.inr (.inr (.inl ⟨i,j,i1,j1,ev,ud⟩)))
  · obtain ⟨i,j,i1,j1,ev⟩ := mixedOf ha.2.1 hd.2.1 hb.2.1 (critSwap ca) cd
      (show ra*a=y1*d+x1*b by omega) e3 (by omega) p1 (by omega) q3
      (mem3Perm mX).1 (mem3Perm (res ha.1 ua)).1 (mem3Perm (res hd.1 ud)).1
      (fun m => notM ub (mem3Perm m).1)
    exact .inr (.inr (.inr (.inr (.inl ⟨i,j,i1,j1,ev,ub⟩))))
  · refine .inl ?_
    intro z hz uz
    rcases only hz uz with h|h|h
    · exact h
    · exact (ub (h ▸ uz)).elim
    · exact (ud (h ▸ uz)).elim
  · obtain ⟨i,j,i1,j1,ev⟩ := mixedOf hb.2.1 hd.2.1 ha.2.1 (critSwap cb) (critSwap cd)
      (show rb*b=y2*d+x2*a by omega) (show rd*d=y3*b+x3*a by omega) (by omega) p2 (by omega) p3
      (mem3Perm mX).2.2.1 (mem3Perm (res hb.1 ub)).2.2.1 (mem3Perm (res hd.1 ud)).2.2.1
      (fun m => notM ua (mem3Perm m).2.2.2.1)
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨i,j,i1,j1,ev,ua⟩)))))
  · refine .inr (.inl ?_)
    intro z hz uz
    rcases only hz uz with h|h|h
    · exact (ua (h ▸ uz)).elim
    · exact h
    · exact (ud (h ▸ uz)).elim
  · refine .inr (.inr (.inl ?_))
    intro z hz uz
    rcases only hz uz with h|h|h
    · exact (ua (h ▸ uz)).elim
    · exact (ub (h ▸ uz)).elim
    · exact h
  · exfalso
    obtain ⟨z,hz,uz⟩ := S.someUse119 xr.1 xr.2.1
    rcases only hz uz with h|h|h
    · exact ua (h ▸ uz)
    · exact ub (h ▸ uz)
    · exact ud (h ▸ uz)


theorem mxComm {c p x y z : Int} (h : S.Mx c p x y z) : S.Mx c p y x z := by
  obtain ⟨i,j,i1,j1,ev,nz⟩ := h
  exact ⟨j,i,j1,i1,by omega,nz⟩

theorem mxUses {c p x y z : Int} (hx : S.Atom x) (hy : S.Atom y) (h : S.Mx c p x y z) :
    S.Uses (S.F+c-p) x ∧ S.Uses (S.F+c-p) y := by
  obtain ⟨i,j,i1,j1,ev,_⟩ := h
  constructor
  · show S.mem (S.F+c-p-x)
    exact S.via (S.add (S.intMul119 hx.1 (show 0≤i-1 by omega)) (S.intMul119 hy.1 (show 0≤j by omega)))
      (by simp only [Int.sub_mul,Int.one_mul]; omega)
  · show S.mem (S.F+c-p-y)
    exact S.via (S.add (S.intMul119 hx.1 (show 0≤i by omega)) (S.intMul119 hy.1 (show 0≤j-1 by omega)))
      (by simp only [Int.sub_mul,Int.one_mul]; omega)

theorem singleUses {c p z : Int} (t : S.PacketNG c k g) (hp : S.ExternalNG g p)
    (sg : S.Single (S.F+c-p) z) : S.Uses (S.F+c-p) z := by
  have xr := t.packet p hp
  obtain ⟨w,hw,uw⟩ := S.someUse119 xr.1 xr.2.1
  exact (sg w hw uw) ▸ uw

/-- Face rigidity from a mixed packet, for a face of the residual triple. -/
theorem mxRigid (e : S.Ex119 c k g a b d) {p x y z : Int}
    (perm : (x=a ∧ y=b ∧ z=d) ∨ (x=a ∧ y=d ∧ z=b) ∨ (x=b ∧ y=d ∧ z=a))
    (hp : S.ExternalNG g p) (h : S.Mx c p x y z) : S.RigidNG x y := by
  have f := e.frame
  have nd := f.nd
  simp at nd
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  obtain ⟨i,j,i1,j1,ev,nz⟩ := h
  rcases perm with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩ <;> subst h1 h2 h3
  · exact S.faceRigid119 e.packet f.ha f.hx ha hb hd (fun w hw => by have := f.gen w hw; omega)
      (by omega) (by omega) (by omega) hp ev i1 j1 nz
  · exact S.faceRigid119 e.packet f.ha f.hx ha hd hb (fun w hw => by have := f.gen w hw; omega)
      (by omega) (by omega) (by omega) hp ev i1 j1 nz
  · exact S.faceRigid119 e.packet f.ha f.hx hb hd ha (fun w hw => by have := f.gen w hw; omega)
      (by omega) (by omega) (by omega) hp ev i1 j1 nz

/-- Two mixed packets on the same face (any face). -/
theorem mmSame119 (e : S.Ex119 c k g a b d) (hz : Hz a b d) {p q r x y z : Int}
    (perm : (x=a ∧ y=b ∧ z=d) ∨ (x=a ∧ y=d ∧ z=b) ∨ (x=b ∧ y=d ∧ z=a))
    (hp : S.ExternalNG g p) (hq : S.ExternalNG g q) (hr : S.ExternalNG g r)
    (pq : p≠q) (rp : r≠p) (rq : r≠q) (kp : S.Mx c p x y z) (kq : S.Mx c q x y z) : False := by
  have dbl : ∀ {a b d : Int}, S.Ex119 c k g a b d → Hz a b d → S.Mx c p a b d → S.Mx c q a b d → False := by
    intro a b d e hz kp kq
    obtain ⟨ra,rb,rd,x1,y1,x2,y2,x3,y3,ca,cb,cd,p1,q1,p2,q2,p3,q3,e1,e2,e3⟩ := hz
    obtain ⟨i,j,i1,j1,ev,nz⟩ := kp
    obtain ⟨u,v,u1,v1,ew,nw⟩ := kq
    exact S.doubledAB119 e ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 hp hq pq ev i1 j1 nz ew u1 v1 nw hr rp rq
  rcases perm with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩ <;> subst h1 h2 h3
  · exact dbl e hz kp kq
  · exact dbl (S.exSwap119 e) (hzSwap hz) kp kq
  · exact dbl (S.exRot119 e) (hzRot hz) kp kq

/-- Mixed packets on all three faces. -/
theorem mmm119 (e : S.Ex119 c k g a b d) {p q r : Int}
    (hp : S.ExternalNG g p) (hq : S.ExternalNG g q) (hr : S.ExternalNG g r)
    (kp : S.Mx c p a b d) (kq : S.Mx c q a d b) (kr : S.Mx c r b d a) : False :=
  S.exchangeRigid119 e (S.mxRigid e (.inl ⟨rfl,rfl,rfl⟩) hp kp)
    (S.mxRigid e (.inr (.inl ⟨rfl,rfl,rfl⟩)) hq kq) (S.mxRigid e (.inr (.inr ⟨rfl,rfl,rfl⟩)) hr kr)


/-- Singleton `a` with mixed packets on `a,b` and on `b,d`: the chains. -/
theorem smmChain119 (e : S.Ex119 c k g a b d) (hz : Hz a b d) {s p q : Int}
    (hs : S.ExternalNG g s) (sg : S.Single (S.F+c-s) a)
    (hp : S.ExternalNG g p) (hq : S.ExternalNG g q)
    (kp : S.Mx c p a b d) (kq : S.Mx c q b d a) : False := by
  obtain ⟨ra,rb,rd,x1,y1,x2,y2,x3,y3,ca,cb,cd,p1,q1,p2,q2,p3,q3,e1,e2,e3⟩ := hz
  have f := e.frame
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  obtain ⟨pa,pb⟩ := S.mxUses ha hb kp
  obtain ⟨qb,qd⟩ := S.mxUses hb hd kq
  obtain ⟨i,j,i1,j1,ev,np⟩ := kp
  obtain ⟨j',l',j1',l1,ew,nq⟩ := kq
  rcases S.slotExternal119 e ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 hp pa pb with
      ⟨l,l0,ly,el⟩|⟨C,C0,Cy,el⟩
  · exact S.cancelSingleton119 e ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 hs sg (p:=p) ly el
      (by show S.mem (S.F+c-p-b-a)
          exact S.via (S.add (S.intMul119 ha.1 (show 0≤i-1 by omega)) (S.intMul119 hb.1 (show 0≤j-1 by omega)))
            (by simp only [Int.sub_mul,Int.one_mul]; omega))
  · rcases S.slotExternal119 (S.exRot119 e) (critSwap cb) (critSwap cd) ca q2 p2 q3 p3 p1 q1
        (by omega) (by omega) e1 hq qb qd with ⟨T,T0,Tx,et⟩|⟨T,T0,Tx,et⟩
    · exact S.chainOpp119 e ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 hs sg hp ev i1 j1 np C0 Cy el
        hq ew j1' l1 nq T0 Tx et
    · exact S.chainSame119 e ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 hs sg hp ev i1 j1 np C0 Cy el
        hq ew j1' l1 nq T0 Tx et

/-- Singleton `a` and two mixed packets on two different faces. -/
theorem smmA119 (e : S.Ex119 c k g a b d) (hz : Hz a b d) {s p q : Int}
    (hs : S.ExternalNG g s) (sg : S.Single (S.F+c-s) a)
    (hp : S.ExternalNG g p) (hq : S.ExternalNG g q) (sp : s≠p) (sq : s≠q) (pq : p≠q)
    (kp : S.Mx c p a b d ∨ S.Mx c p a d b ∨ S.Mx c p b d a)
    (kq : S.Mx c q a b d ∨ S.Mx c q a d b ∨ S.Mx c q b d a) : False := by
  have f := e.frame
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  have us := S.singleUses e.packet hs sg
  have center : ∀ {p q : Int}, S.ExternalNG g p → S.ExternalNG g q → p≠q → s≠p → s≠q →
      S.Mx c p a b d → S.Mx c q a d b → False := by
    intro p q hp hq pq sp sq kp kq
    exact S.centerClose119 e (r:=b) (s:=a) (t:=d) (.inr (.inl ⟨rfl,rfl,rfl⟩))
      (S.rigidSymm119 (S.mxRigid e (.inl ⟨rfl,rfl,rfl⟩) hp kp))
      (S.mxRigid e (.inr (.inl ⟨rfl,rfl,rfl⟩)) hq kq) hs hp hq sp sq pq us
      (S.mxUses ha hb kp).1 (S.mxUses ha hd kq).1
  have swapChain : ∀ {p q : Int}, S.ExternalNG g p → S.ExternalNG g q →
      S.Mx c p a d b → S.Mx c q b d a → False := by
    intro p q hp hq kp kq
    exact S.smmChain119 (S.exSwap119 e) (hzSwap hz) hs sg hp hq kp (S.mxComm kq)
  obtain ⟨r,hr,rp,rq⟩ : ∃ r, S.ExternalNG g r ∧ r≠p ∧ r≠q := ⟨s,hs,sp,sq⟩
  rcases kp with kp|kp|kp <;> rcases kq with kq|kq|kq
  · exact S.mmSame119 e hz (.inl ⟨rfl,rfl,rfl⟩) hp hq hr pq rp rq kp kq
  · exact center hp hq pq sp sq kp kq
  · exact S.smmChain119 e hz hs sg hp hq kp kq
  · exact center hq hp (Ne.symm pq) sq sp kq kp
  · exact S.mmSame119 e hz (.inr (.inl ⟨rfl,rfl,rfl⟩)) hp hq hr pq rp rq kp kq
  · exact swapChain hp hq kp kq
  · exact S.smmChain119 e hz hs sg hq hp kq kp
  · exact swapChain hq hp kq kp
  · exact S.mmSame119 e hz (.inr (.inr ⟨rfl,rfl,rfl⟩)) hp hq hr pq rp rq kp kq

/-- Two singletons on `a,b` and a mixed packet on any face. -/
theorem ssmAB119 (e : S.Ex119 c k g a b d) (hz : Hz a b d) {sa sb p : Int}
    (ha' : S.ExternalNG g sa) (hb' : S.ExternalNG g sb)
    (ga : S.Single (S.F+c-sa) a) (gb : S.Single (S.F+c-sb) b) (hp : S.ExternalNG g p)
    (kp : S.Mx c p a b d ∨ S.Mx c p a d b ∨ S.Mx c p b d a) : False := by
  obtain ⟨ra,rb,rd,x1,y1,x2,y2,x3,y3,ca,cb,cd,p1,q1,p2,q2,p3,q3,e1,e2,e3⟩ := hz
  rcases kp with kp|kp|kp
  · obtain ⟨i,j,i1,j1,ev,_⟩ := kp
    exact S.twoOneAB119 e ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 ha' hb' ga gb hp ev i1 j1
  · have r := S.mxRigid e (.inr (.inl ⟨rfl,rfl,rfl⟩)) hp kp
    obtain ⟨i,j,i1,j1,ev,nb⟩ := kp
    exact S.twoOneAD119 e ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 ha' hb' ga gb hp ev i1 j1 nb r
  · have r := S.mxRigid e (.inr (.inr ⟨rfl,rfl,rfl⟩)) hp kp
    obtain ⟨i,j,i1,j1,ev,na⟩ := kp
    exact S.twoOneBD119 e ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 ha' hb' ga gb hp ev i1 j1 na r


/-- Mixed-face disjunction for the residual triple. -/
def MF (c p a b d : Int) : Prop := S.Mx c p a b d ∨ S.Mx c p a d b ∨ S.Mx c p b d a

/-- Singleton on any residual axis plus two mixed packets. -/
theorem smmAny119 (e : S.Ex119 c k g a b d) (hz : Hz a b d) {s p q z : Int}
    (hzz : z=a ∨ z=b ∨ z=d)
    (hs : S.ExternalNG g s) (sg : S.Single (S.F+c-s) z)
    (hp : S.ExternalNG g p) (hq : S.ExternalNG g q) (sp : s≠p) (sq : s≠q) (pq : p≠q)
    (kp : S.MF c p a b d) (kq : S.MF c q a b d) : False := by
  rcases hzz with h|h|h <;> subst z
  · exact S.smmA119 e hz hs sg hp hq sp sq pq kp kq
  · have tr : ∀ {w}, S.MF c w a b d → S.Mx c w b d a ∨ S.Mx c w b a d ∨ S.Mx c w d a b :=
      fun h => h.elim (fun h => .inr (.inl (S.mxComm h))) (fun h => h.elim
        (fun h => .inr (.inr (S.mxComm h))) .inl)
    exact S.smmA119 (S.exRot119 e) (hzRot hz) hs sg hp hq sp sq pq (tr kp) (tr kq)
  · have tr : ∀ {w}, S.MF c w a b d → S.Mx c w d a b ∨ S.Mx c w d b a ∨ S.Mx c w a b d :=
      fun h => h.elim (fun h => .inr (.inr h)) (fun h => h.elim
        (fun h => .inl (S.mxComm h)) (fun h => .inr (.inl (S.mxComm h))))
    exact S.smmA119 (S.exRot119 (S.exRot119 e)) (hzRot (hzRot hz)) hs sg hp hq sp sq pq (tr kp) (tr kq)

/-- Two singletons on distinct residual axes plus one mixed packet. -/
theorem ssmAny119 (e : S.Ex119 c k g a b d) (hz : Hz a b d) {s₁ s₂ p z₁ z₂ : Int}
    (h₁ : z₁=a ∨ z₁=b ∨ z₁=d) (h₂ : z₂=a ∨ z₂=b ∨ z₂=d) (zz : z₁≠z₂)
    (hs₁ : S.ExternalNG g s₁) (g₁ : S.Single (S.F+c-s₁) z₁)
    (hs₂ : S.ExternalNG g s₂) (g₂ : S.Single (S.F+c-s₂) z₂)
    (hp : S.ExternalNG g p) (kp : S.MF c p a b d) : False := by
  have tSw : S.MF c p a b d → S.Mx c p a d b ∨ S.Mx c p a b d ∨ S.Mx c p d b a :=
    fun h => h.elim (fun h => .inr (.inl h)) (fun h => h.elim .inl (fun h => .inr (.inr (S.mxComm h))))
  have tRot : S.MF c p a b d → S.Mx c p b d a ∨ S.Mx c p b a d ∨ S.Mx c p d a b :=
    fun h => h.elim (fun h => .inr (.inl (S.mxComm h))) (fun h => h.elim
      (fun h => .inr (.inr (S.mxComm h))) .inl)
  rcases h₁ with h|h|h <;> rcases h₂ with h'|h'|h' <;> subst z₁ z₂ <;>
    first | exact (zz rfl).elim | skip
  · exact S.ssmAB119 e hz hs₁ hs₂ g₁ g₂ hp kp
  · exact S.ssmAB119 (S.exSwap119 e) (hzSwap hz) hs₁ hs₂ g₁ g₂ hp (tSw kp)
  · exact S.ssmAB119 e hz hs₂ hs₁ g₂ g₁ hp kp
  · exact S.ssmAB119 (S.exRot119 e) (hzRot hz) hs₁ hs₂ g₁ g₂ hp (tRot kp)
  · exact S.ssmAB119 (S.exSwap119 e) (hzSwap hz) hs₂ hs₁ g₂ g₁ hp (tSw kp)
  · exact S.ssmAB119 (S.exRot119 e) (hzRot hz) hs₂ hs₁ g₂ g₁ hp (tRot kp)

/-- Three singletons. -/
theorem sssAny119 (e : S.Ex119 c k g a b d) (hz : Hz a b d) {s₁ s₂ s₃ z₁ z₂ z₃ : Int}
    (h₁ : z₁=a ∨ z₁=b ∨ z₁=d) (h₂ : z₂=a ∨ z₂=b ∨ z₂=d) (h₃ : z₃=a ∨ z₃=b ∨ z₃=d)
    (hs₁ : S.ExternalNG g s₁) (hs₂ : S.ExternalNG g s₂) (hs₃ : S.ExternalNG g s₃)
    (n₁ : s₁≠s₂) (n₂ : s₁≠s₃) (n₃ : s₂≠s₃)
    (g₁ : S.Single (S.F+c-s₁) z₁) (g₂ : S.Single (S.F+c-s₂) z₂) (g₃ : S.Single (S.F+c-s₃) z₃) :
    False := by
  obtain ⟨ra,rb,rd,x1,y1,x2,y2,x3,y3,ca,cb,cd,p1,q1,p2,q2,p3,q3,e1,e2,e3⟩ := hz
  have f := e.frame
  have t := e.packet
  have at3 : ∀ {z}, (z=a ∨ z=b ∨ z=d) → S.Atom z := fun h => by
    rcases h with h|h|h <;> subst h <;> first | exact f.hi | exact f.hj | exact f.hk
  have same : ∀ {s s' z}, S.ExternalNG g s → S.ExternalNG g s' → s≠s' → (z=a ∨ z=b ∨ z=d) →
      S.Single (S.F+c-s) z → S.Single (S.F+c-s') z → False :=
    fun hs hs' ne hz g g' => ne (S.singletonOne119 t hs hs' (at3 hz) g g')
  have T := fun {sa sb sd} ha hb hd ga gb gd =>
    S.threeSingletons119 e ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 (sa:=sa) (sb:=sb) (sd:=sd) ha hb hd ga gb gd
  rcases h₁ with h|h|h <;> rcases h₂ with h'|h'|h' <;> rcases h₃ with h''|h''|h'' <;>
    subst z₁ z₂ z₃ <;>
    first
    | exact same hs₁ hs₂ n₁ (by simp) g₁ g₂
    | exact same hs₁ hs₃ n₂ (by simp) g₁ g₃
    | exact same hs₂ hs₃ n₃ (by simp) g₂ g₃
    | exact T hs₁ hs₂ hs₃ g₁ g₂ g₃ | exact T hs₁ hs₃ hs₂ g₁ g₃ g₂ | exact T hs₂ hs₁ hs₃ g₂ g₁ g₃
    | exact T hs₂ hs₃ hs₁ g₂ g₃ g₁ | exact T hs₃ hs₁ hs₂ g₃ g₁ g₂ | exact T hs₃ hs₂ hs₁ g₃ g₂ g₁


/-- An external whose packet uses all three residual atoms is an endpoint. -/
theorem endOf119 (e : S.Ex119 c k g a b d) {ra rb rd x1 y1 x2 y2 x3 y3 : Int}
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (e1 : ra*a=x1*b+y1*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b)
    {p : Int} (hp : S.ExternalNG g p)
    (ua : S.Uses (S.F+c-p) a) (ub : S.Uses (S.F+c-p) b) (ud : S.Uses (S.F+c-p) d) :
    p=-a+(x1-1)*b+(rd-1)*d ∨ p=-a+(rb-1)*b+(y1-1)*d := by
  have f := e.frame
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  have del := e.packet.deletion p hp
  have ret : ∀ {w}, S.Atom w → S.Uses (S.F+c-p) w → Mem3 a b d (p+w) := by
    intro w hw uw
    obtain ⟨_,_,m,nc,nk,_⟩ := del w hw uw
    exact S.residualMem119 f m nc nk
  exact pfTwo ha.2.1 hb.2.1 hd.2.1 ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
    (fun m => hp.1.1.1 (S.memOfMem3 ha.1 hb.1 hd.1 m)) (ret ha ua) (ret hb ub) (ret hd ud)

/-- Two endpoint externals (packets using all three atoms) leave no room for a
third external. -/
theorem endPair119 (e : S.Ex119 c k g a b d) (hz : Hz a b d) {u v w : Int}
    (hu : S.ExternalNG g u) (hv : S.ExternalNG g v) (hw : S.ExternalNG g w)
    (uv : u≠v) (wu : w≠u) (wv : w≠v)
    (eu : S.Uses (S.F+c-u) a ∧ S.Uses (S.F+c-u) b ∧ S.Uses (S.F+c-u) d)
    (ev : S.Uses (S.F+c-v) a ∧ S.Uses (S.F+c-v) b ∧ S.Uses (S.F+c-v) d) : False := by
  have kw := S.classify119 e hz hw
  obtain ⟨ra,rb,rd,x1,y1,x2,y2,x3,y3,ca,cb,cd,p1,q1,p2,q2,p3,q3,e1,e2,e3⟩ := hz
  have f := e.frame
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  have pu := S.endOf119 e ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 hu eu.1 eu.2.1 eu.2.2
  have pv := S.endOf119 e ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 hv ev.1 ev.2.1 ev.2.2
  have noS : ∀ {z}, (z=a ∨ z=b ∨ z=d) → S.Single (S.F+c-w) z → False := fun hz' sg =>
    S.endNoSingle119 e ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 hu pu eu.1 eu.2.1 eu.2.2 hw hz' sg
  have two : (S.Uses (S.F+c-w) a ∧ S.Uses (S.F+c-w) b) ∨ (S.Uses (S.F+c-w) a ∧ S.Uses (S.F+c-w) d) ∨
      (S.Uses (S.F+c-w) b ∧ S.Uses (S.F+c-w) d) := by
    rcases kw with h|h|h|h|h|h|h
    · exact (noS (.inl rfl) h).elim
    · exact (noS (.inr (.inl rfl)) h).elim
    · exact (noS (.inr (.inr rfl)) h).elim
    · exact .inl (S.mxUses ha hb h)
    · exact .inr (.inl (S.mxUses ha hd h))
    · exact .inr (.inr (S.mxUses hb hd h))
    · exact .inl ⟨h.1,h.2.1⟩
  rcases pu with h|h <;> rcases pv with h'|h'
  · exact uv (by omega)
  · exact S.lineKill119 e ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 hu h hv h' hw wu wv two
  · exact S.lineKill119 e ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 hv h' hu h hw wv wu two
  · exact uv (by omega)

/-- An endpoint external together with any two further externals. -/
theorem eCase119 (e : S.Ex119 c k g a b d) (hz : Hz a b d) {p q r : Int}
    (hp : S.ExternalNG g p) (hq : S.ExternalNG g q) (hr : S.ExternalNG g r)
    (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (ep : S.Uses (S.F+c-p) a ∧ S.Uses (S.F+c-p) b ∧ S.Uses (S.F+c-p) d) : False := by
  have kq := S.classify119 e hz hq
  have kr := S.classify119 e hz hr
  have hz' := hz
  obtain ⟨ra,rb,rd,x1,y1,x2,y2,x3,y3,ca,cb,cd,p1,q1,p2,q2,p3,q3,e1,e2,e3⟩ := hz'
  have f := e.frame
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  have pp := S.endOf119 e ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 hp ep.1 ep.2.1 ep.2.2
  have noS : ∀ {w z}, S.ExternalNG g w → (z=a ∨ z=b ∨ z=d) → S.Single (S.F+c-w) z → False :=
    fun hw hz' sg => S.endNoSingle119 e ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 hp pp ep.1 ep.2.1 ep.2.2 hw hz' sg
  have mf : ∀ {w}, S.ExternalNG g w → (S.Single (S.F+c-w) a ∨ S.Single (S.F+c-w) b ∨ S.Single (S.F+c-w) d ∨
      S.Mx c w a b d ∨ S.Mx c w a d b ∨ S.Mx c w b d a ∨
      (S.Uses (S.F+c-w) a ∧ S.Uses (S.F+c-w) b ∧ S.Uses (S.F+c-w) d)) →
      S.MF c w a b d ∨ (S.Uses (S.F+c-w) a ∧ S.Uses (S.F+c-w) b ∧ S.Uses (S.F+c-w) d) := by
    intro w hw h
    rcases h with h|h|h|h|h|h|h
    · exact (noS hw (.inl rfl) h).elim
    · exact (noS hw (.inr (.inl rfl)) h).elim
    · exact (noS hw (.inr (.inr rfl)) h).elim
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr h))
    · exact .inr h
  rcases mf hq kq with kq|kq
  · rcases mf hr kr with kr|kr
    · -- two mixed packets: same face, or a common center used by all three
      have uP := ep
      rcases kq with kq|kq|kq <;> rcases kr with kr|kr|kr
      · exact S.mmSame119 e hz (.inl ⟨rfl,rfl,rfl⟩) hq hr hp qr pq pr kq kr
      · exact S.centerClose119 e (r:=b) (s:=a) (t:=d) (.inr (.inl ⟨rfl,rfl,rfl⟩))
          (S.rigidSymm119 (S.mxRigid e (.inl ⟨rfl,rfl,rfl⟩) hq kq))
          (S.mxRigid e (.inr (.inl ⟨rfl,rfl,rfl⟩)) hr kr) hp hq hr pq pr qr uP.1
          (S.mxUses ha hb kq).1 (S.mxUses ha hd kr).1
      · exact S.centerClose119 e (r:=a) (s:=b) (t:=d) (.inl ⟨rfl,rfl,rfl⟩)
          (S.mxRigid e (.inl ⟨rfl,rfl,rfl⟩) hq kq)
          (S.mxRigid e (.inr (.inr ⟨rfl,rfl,rfl⟩)) hr kr) hp hq hr pq pr qr uP.2.1
          (S.mxUses ha hb kq).2 (S.mxUses hb hd kr).1
      · exact S.centerClose119 e (r:=b) (s:=a) (t:=d) (.inr (.inl ⟨rfl,rfl,rfl⟩))
          (S.rigidSymm119 (S.mxRigid e (.inl ⟨rfl,rfl,rfl⟩) hr kr))
          (S.mxRigid e (.inr (.inl ⟨rfl,rfl,rfl⟩)) hq kq) hp hr hq pr pq (Ne.symm qr) uP.1
          (S.mxUses ha hb kr).1 (S.mxUses ha hd kq).1
      · exact S.mmSame119 e hz (.inr (.inl ⟨rfl,rfl,rfl⟩)) hq hr hp qr pq pr kq kr
      · exact S.centerClose119 e (r:=a) (s:=d) (t:=b) (.inr (.inr ⟨rfl,rfl,rfl⟩))
          (S.mxRigid e (.inr (.inl ⟨rfl,rfl,rfl⟩)) hq kq)
          (S.rigidSymm119 (S.mxRigid e (.inr (.inr ⟨rfl,rfl,rfl⟩)) hr kr)) hp hq hr pq pr qr uP.2.2
          (S.mxUses ha hd kq).2 (S.mxUses hb hd kr).2
      · exact S.centerClose119 e (r:=a) (s:=b) (t:=d) (.inl ⟨rfl,rfl,rfl⟩)
          (S.mxRigid e (.inl ⟨rfl,rfl,rfl⟩) hr kr)
          (S.mxRigid e (.inr (.inr ⟨rfl,rfl,rfl⟩)) hq kq) hp hr hq pr pq (Ne.symm qr) uP.2.1
          (S.mxUses ha hb kr).2 (S.mxUses hb hd kq).1
      · exact S.centerClose119 e (r:=a) (s:=d) (t:=b) (.inr (.inr ⟨rfl,rfl,rfl⟩))
          (S.mxRigid e (.inr (.inl ⟨rfl,rfl,rfl⟩)) hr kr)
          (S.rigidSymm119 (S.mxRigid e (.inr (.inr ⟨rfl,rfl,rfl⟩)) hq kq)) hp hr hq pr pq (Ne.symm qr) uP.2.2
          (S.mxUses ha hd kr).2 (S.mxUses hb hd kq).2
      · exact S.mmSame119 e hz (.inr (.inr ⟨rfl,rfl,rfl⟩)) hq hr hp qr pq pr kq kr
    · exact S.endPair119 e hz hp hr hq pr (Ne.symm pq) qr ep kr
  · exact S.endPair119 e hz hp hq hr pq (Ne.symm pr) (Ne.symm qr) ep kq


/-- Three mixed packets. -/
theorem mmmAny119 (e : S.Ex119 c k g a b d) (hz : Hz a b d) {p q r : Int}
    (hp : S.ExternalNG g p) (hq : S.ExternalNG g q) (hr : S.ExternalNG g r)
    (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (kp : S.MF c p a b d) (kq : S.MF c q a b d) (kr : S.MF c r a b d) : False := by
  have M := fun {x y z : Int} (perm : (x=a ∧ y=b ∧ z=d) ∨ (x=a ∧ y=d ∧ z=b) ∨ (x=b ∧ y=d ∧ z=a))
    {u v w : Int} (hu : S.ExternalNG g u) (hv : S.ExternalNG g v) (hw : S.ExternalNG g w)
    (uv : u≠v) (wu : w≠u) (wv : w≠v) (ku : S.Mx c u x y z) (kv : S.Mx c v x y z) =>
    S.mmSame119 e hz perm hu hv hw uv wu wv ku kv
  rcases kp with kp|kp|kp <;> rcases kq with kq|kq|kq <;> rcases kr with kr|kr|kr <;>
    first
    | exact M (.inl ⟨rfl,rfl,rfl⟩) hp hq hr pq (Ne.symm pr) (Ne.symm qr) kp kq
    | exact M (.inr (.inl ⟨rfl,rfl,rfl⟩)) hp hq hr pq (Ne.symm pr) (Ne.symm qr) kp kq
    | exact M (.inr (.inr ⟨rfl,rfl,rfl⟩)) hp hq hr pq (Ne.symm pr) (Ne.symm qr) kp kq
    | exact M (.inl ⟨rfl,rfl,rfl⟩) hp hr hq pr (Ne.symm pq) qr kp kr
    | exact M (.inr (.inl ⟨rfl,rfl,rfl⟩)) hp hr hq pr (Ne.symm pq) qr kp kr
    | exact M (.inr (.inr ⟨rfl,rfl,rfl⟩)) hp hr hq pr (Ne.symm pq) qr kp kr
    | exact M (.inl ⟨rfl,rfl,rfl⟩) hq hr hp qr pq pr kq kr
    | exact M (.inr (.inl ⟨rfl,rfl,rfl⟩)) hq hr hp qr pq pr kq kr
    | exact M (.inr (.inr ⟨rfl,rfl,rfl⟩)) hq hr hp qr pq pr kq kr
    | exact S.mmm119 e hp hq hr kp kq kr | exact S.mmm119 e hp hr hq kp kr kq
    | exact S.mmm119 e hq hp hr kq kp kr | exact S.mmm119 e hq hr hp kq kr kp
    | exact S.mmm119 e hr hp hq kr kp kq | exact S.mmm119 e hr hq hp kr kq kp

/-- **The nonsymmetric residual case of the exchange setting is impossible.**
Every profile of three externals is closed: endpoints (`eCase119`), three mixed
packets, one singleton and two mixed, two singletons and one mixed, three
singletons.  Valid for every residual gcd. -/
theorem nonsym119 (e : S.Ex119 c k g a b d) (hz : Hz a b d) : False := by
  have f := e.frame
  have t := e.packet
  have at3 : ∀ {z}, (z=a ∨ z=b ∨ z=d) → S.Atom z := fun h => by
    rcases h with h|h|h <;> subst h <;> first | exact f.hi | exact f.hj | exact f.hk
  obtain ⟨p,q,r,hp,hq,hr,pq,pr,qr⟩ := e.outs
  have red : ∀ {w}, S.ExternalNG g w → (∀ {u v}, S.ExternalNG g u → S.ExternalNG g v → w≠u → w≠v → u≠v → False) ∨
      ((∃ z, (z=a ∨ z=b ∨ z=d) ∧ S.Single (S.F+c-w) z) ∨ S.MF c w a b d) := by
    intro w hw
    rcases S.classify119 e hz hw with h|h|h|h|h|h|h
    · exact .inr (.inl ⟨a,.inl rfl,h⟩)
    · exact .inr (.inl ⟨b,.inr (.inl rfl),h⟩)
    · exact .inr (.inl ⟨d,.inr (.inr rfl),h⟩)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))
    · exact .inl (fun hu hv wu wv uv => S.eCase119 e hz hw hu hv wu wv uv h)
  rcases red hp with E|kp
  · exact E hq hr pq pr qr
  rcases red hq with E|kq
  · exact E hp hr (Ne.symm pq) qr pr
  rcases red hr with E|kr
  · exact E hp hq (Ne.symm pr) (Ne.symm qr) pq
  have one : ∀ {u v z z'}, S.ExternalNG g u → S.ExternalNG g v → u≠v → (z=a ∨ z=b ∨ z=d) →
      S.Single (S.F+c-u) z → S.Single (S.F+c-v) z' → z=z' → False := by
    intro u v z z' hu hv uv hz' gu gv zz
    subst zz
    exact uv (S.singletonOne119 t hu hv (at3 hz') gu gv)
  rcases kp with ⟨z₁,h₁,g₁⟩|kp <;> rcases kq with ⟨z₂,h₂,g₂⟩|kq <;> rcases kr with ⟨z₃,h₃,g₃⟩|kr
  · exact S.sssAny119 e hz h₁ h₂ h₃ hp hq hr pq pr qr g₁ g₂ g₃
  · by_cases zz : z₁=z₂
    · exact one hp hq pq h₁ g₁ g₂ zz
    · exact S.ssmAny119 e hz h₁ h₂ zz hp g₁ hq g₂ hr kr
  · by_cases zz : z₁=z₃
    · exact one hp hr pr h₁ g₁ g₃ zz
    · exact S.ssmAny119 e hz h₁ h₃ zz hp g₁ hr g₃ hq kq
  · exact S.smmAny119 e hz h₁ hp g₁ hq hr pq pr qr kq kr
  · by_cases zz : z₂=z₃
    · exact one hq hr qr h₂ g₂ g₃ zz
    · exact S.ssmAny119 e hz h₂ h₃ zz hq g₂ hr g₃ hp kp
  · exact S.smmAny119 e hz h₂ hq g₂ hp hr (Ne.symm pq) qr pr kp kr
  · exact S.smmAny119 e hz h₃ hr g₃ hp hq (Ne.symm pr) (Ne.symm qr) pq kp kq
  · exact S.mmmAny119 e hz hp hq hr pq pr qr kp kq kr

end P20.NS
