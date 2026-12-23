module

public import P20.NonAS.Exchange.Dbl119

@[expose] public section

namespace P20.NS
open P20.Herzog
variable (S : NS) {c k g a b d : Int}

/-! One singleton and two mixed packets on the path `a,b`—`b,d`
(E10 Doc 9 and Doc 18, every residual gcd).  A single singleton cap bounds the
a-coordinate; the maximal-a factorization of `K` then has subcritical `b,d`
coordinates, and comparing the deletion factorizations with it along the
appropriate two-coordinate fiber fixes the whole normal form. -/

/-- A singleton on `a` gives the maximal-a factorization
`K=(u-1)a+R b+S d` with `R<C_b`, `S<C_d`, and caps the a-coordinate. -/
theorem oneCentral119 (e : S.Ex119 c k g a b d) {ra rb rd x1 y1 x2 y2 x3 y3 : Int}
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (e1 : ra*a=x1*b+y1*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b)
    {sa : Int} (ha' : S.ExternalNG g sa) (ga : S.Single (S.F+c-sa) a) :
    ∃ u R W : Int, 2≤u ∧ u<ra ∧ 0≤R ∧ R<rb ∧ 0≤W ∧ W<rd ∧ sa=S.F+c-u*a ∧
      S.F+c=(u-1)*a+R*b+W*d ∧
      (∀ i j l : Int, 0≤i → 0≤j → 0≤l → S.F+c=i*a+j*b+l*d → i<u) := by
  have f := e.frame
  have nd := f.nd
  simp at nd
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  have t := e.packet
  obtain ⟨ma,_,_⟩ := t.packet sa ha'
  obtain ⟨u,u0,ur,eu⟩ := S.singleBelow119 ma ha hb hd (by omega) ga p1 q1 e1
  have nu : ¬ S.mem (S.F+c-u*a) := by rw [show S.F+c-u*a=sa by omega]; exact ha'.1.1.1
  have yu : S.mem (S.F+c-(u-1)*a) := by
    rw [Int.sub_mul,Int.one_mul,show S.F+c-(u*a-a)=sa+a by omega]; exact ha'.1.1.2 _ ha.1 ha.2.1
  have u2 : 2≤u := by
    apply Classical.byContradiction; intro z
    rcases (show u=0 ∨ u=1 by omega) with h|h <;> subst h
    · simp at eu; have := (t.packet sa ha').2.1; omega
    · exact (t.packet sa ha').2.2 (by rw [eu]; simpa using ha)
  have capped : ∀ i j l : Int, 0≤i → 0≤j → 0≤l → S.F+c=i*a+j*b+l*d → i<u := by
    intro i j l hi hj hl h
    apply Classical.byContradiction; intro z; apply nu
    have := S.memOfMem3 ha.1 hb.1 hd.1 ⟨i-u,j,l,by omega,hj,hl,rfl⟩
    exact S.via this (by rw [Int.sub_mul]; omega)
  have sy : S.mem (S.F+c-(S.F+c-(u-1)*a)) := by
    rw [show S.F+c-(S.F+c-(u-1)*a)=(u-1)*a by omega]
    exact S.intMul119 ha.1 (show 0≤u-1 by omega)
  have cf := S.core119 t sy
  obtain ⟨ia,R,W,hia,hR,hW,Ea⟩ := S.residualMem119 f yu cf.1 cf.2
  have Ea' : S.F+c=(ia+(u-1))*a+R*b+W*d := by rw [Int.add_mul]; omega
  have c1 := capped _ _ _ (by omega) hR hW Ea'
  have ia0 : ia=0 := by omega
  subst ia0
  simp at Ea'
  refine ⟨u,R,W,u2,ur,hR,?_,hW,?_,by omega,Ea',capped⟩
  · apply Classical.byContradiction; intro z
    have := capped (u-1+x2) (R-rb) (W+y2) (by omega) (by omega) (by omega)
      (by simp only [Int.add_mul,Int.sub_mul] at Ea' ⊢; omega)
    omega
  · apply Classical.byContradiction; intro z
    have := capped (u-1+x3) (R+y3) (W-rd) (by omega) (by omega) (by omega)
      (by simp only [Int.add_mul,Int.sub_mul] at Ea' ⊢; omega)
    omega

/-- The packet on the face `a,b` at the endpoint `h2` is the first step of the
b-arm: `X_p=(u-α1)a+j b` and `S=C_d-1-C`. -/
theorem armStep119 (e : S.Ex119 c k g a b d) {ra rb rd x1 y1 x2 y2 x3 y3 : Int}
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (e1 : ra*a=x1*b+y1*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b)
    {u R W : Int} (u2 : 2≤u) (ur : u<ra) (R0 : 0≤R) (Rr : R<rb) (W0 : 0≤W) (Wr : W<rd)
    (EC : S.F+c=(u-1)*a+R*b+W*d)
    (capped : ∀ i j l : Int, 0≤i → 0≤j → 0≤l → S.F+c=i*a+j*b+l*d → i<u)
    {p i j C : Int} (hp : S.ExternalNG g p)
    (xp : S.F+c-p=i*a+j*b) (i1 : 1≤i) (j1 : 1≤j) (np : ¬ S.Uses (S.F+c-p) d)
    (C0 : 0≤C) (Cy : C<y1) (cp : p=-a+(rb-1)*b+(y1-1)*d-C*d) :
    i=u-x2 ∧ R=j-1 ∧ W=rd-1-C := by
  have f := e.frame
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  have mem3 : ∀ {w : Int}, Mem3 a b d w → S.mem w := fun h => S.memOfMem3 ha.1 hb.1 hd.1 h
  obtain ⟨s1,s2,s3⟩ := herzog ha.2.1 hb.2.1 hd.2.1 ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
  have jr : j<rb := by
    apply Classical.byContradiction; intro z; apply np
    show S.mem (S.F+c-p-d)
    exact mem3 ⟨i+x2,j-rb,y2-1,by omega,by omega,by omega,by
      simp only [Int.add_mul,Int.sub_mul,Int.one_mul]; omega⟩
  have K1 : S.F+c=(i-1)*a+(j+rb-1)*b+(y1-1-C)*d := by
    simp only [Int.sub_mul,Int.add_mul,Int.one_mul] at cp ⊢; omega
  have c1 := capped _ _ _ (by omega) (by omega) (by omega) K1
  obtain ⟨t,A,B,Cq⟩ := fiber (a:=a) (b:=d) (d:=b) ha.2.1 hd.2.1 hb.2.1 (critSwap ca) cd cb
    q1 p1 p3 q3 p2 q2 (by omega) e3 e2
    (i:=u-1) (j:=W) (l:=R) (i':=i-1) (j':=y1-1-C) (l':=j+rb-1) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  rcases mulCases t rb cb.1 with h|h|h|h
  · omega
  · omega
  · obtain ⟨t1,_⟩ := h; subst t1; simp at A B Cq; omega
  · omega

/-- Opposite endpoints: singleton `ua`, a packet on `a,b` at `h2`, a packet on
`b,d` at `h1` (written in the orientation `(b,d,a)`).  Impossible. -/
theorem chainOpp119 (e : S.Ex119 c k g a b d) {ra rb rd x1 y1 x2 y2 x3 y3 : Int}
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (e1 : ra*a=x1*b+y1*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b)
    {sa p q i j j' l' C T : Int} (ha' : S.ExternalNG g sa) (ga : S.Single (S.F+c-sa) a)
    (hp : S.ExternalNG g p)
    (xp : S.F+c-p=i*a+j*b) (i1 : 1≤i) (j1 : 1≤j) (np : ¬ S.Uses (S.F+c-p) d)
    (C0 : 0≤C) (Cy : C<y1) (cp : p=-a+(rb-1)*b+(y1-1)*d-C*d)
    (hq : S.ExternalNG g q)
    (xq : S.F+c-q=j'*b+l'*d) (j1' : 1≤j') (l1 : 1≤l') (nq : ¬ S.Uses (S.F+c-q) a)
    (T0 : 0≤T) (Tx : T<x3) (tq : q=-b+(y2-1)*d+(ra-1)*a-T*a) : False := by
  have f := e.frame
  have nd := f.nd
  simp at nd
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  have t := e.packet
  have mem3 : ∀ {w : Int}, Mem3 a b d w → S.mem w := fun h => S.memOfMem3 ha.1 hb.1 hd.1 h
  obtain ⟨s1,s2,s3⟩ := herzog ha.2.1 hb.2.1 hd.2.1 ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
  obtain ⟨u,R,W,u2,ur,R0,Rr,W0,Wr,eu,EC,capped⟩ :=
    S.oneCentral119 e p1 q1 p2 q2 p3 q3 e1 e2 e3 ha' ga
  obtain ⟨ei,eR,eW⟩ := S.armStep119 e ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 u2 ur R0 Rr W0 Wr EC
    capped hp xp i1 j1 np C0 Cy cp
  have jr : j'<rb := by
    apply Classical.byContradiction; intro z; apply nq
    show S.mem (S.F+c-q-a)
    exact mem3 ⟨x2-1,j'-rb,l'+y2,by omega,by omega,by omega,by
      simp only [Int.add_mul,Int.sub_mul,Int.one_mul]; omega⟩
  have lr : l'<rd := by
    apply Classical.byContradiction; intro z; apply nq
    show S.mem (S.F+c-q-a)
    exact mem3 ⟨x3-1,j'+y3,l'-rd,by omega,by omega,by omega,by
      simp only [Int.add_mul,Int.sub_mul,Int.one_mul]; omega⟩
  have K2 : S.F+c=(ra-1-T)*a+(j'-1)*b+(l'+y2-1)*d := by
    simp only [Int.sub_mul,Int.add_mul,Int.one_mul] at tq ⊢; omega
  have c2 := capped _ _ _ (by omega) (by omega) (by omega) K2
  obtain ⟨s,A,B,Cq⟩ := fiber ha.2.1 hb.2.1 hd.2.1 ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
    (i:=u-1) (j:=R) (l:=W) (i':=ra-1-T) (j':=j'-1) (l':=l'+y2-1) (EC.symm.trans K2)
    (by omega) (by omega) (by omega) (by omega)
  have s0 : s=0 := by
    rcases mulCases s rd cd.1 with h|h|h|h <;> omega
  subst s0
  simp at A B Cq
  -- δ2 ≥ 2 : otherwise q+a and sa+b are PF returns summing to K
  have y22 : 2≤y2 := by
    apply Classical.byContradiction; intro z
    have y21 : y2=1 := by omega
    subst y21
    have Ta : T*a=ra*a-u*a := by rw [show T=ra-u by omega,Int.sub_mul]
    have m2 : S.mem (S.F+c-(q+a)) := by
      rw [show S.F+c-(q+a)=sa+b by simp only [Int.sub_mul,Int.one_mul] at tq; omega]
      exact ha'.1.1.2 _ hb.1 hb.2.1
    have cf := S.core119 t m2
    have r := S.residualMem119 f (hq.1.1.2 _ ha.1 ha.2.1) cf.1 cf.2
    apply critGap (a:=b) (b:=a) (d:=d) hb.2.1 ha.2.1 hd.2.1 ca ur (w:=b) (.inl rfl)
    obtain ⟨i0,j0,l0,hi0,hj0,hl0,E0⟩ := r
    exact ⟨j0,i0,l0,hj0,hi0,hl0,by simp only [Int.sub_mul,Int.one_mul] at tq; omega⟩
  have cv1 : ∀ w, S.Atom w → w=a ∨ w=b ∨ w=d ∨ w=c ∨ w=k := fun z hz => by
    have := f.gen z hz; omega
  have rab := S.faceRigid119 t f.ha f.hx ha hb hd cv1 nd.2.2.1.1 nd.2.2.1.2 nd.2.2.2 hp xp i1 j1 np
  have rbd := S.faceRigid119 t f.ha f.hx hb hd ha (fun z hz => by have := cv1 z hz; omega)
    nd.2.2.2 (Ne.symm nd.2.2.1.1) (Ne.symm nd.2.2.1.2) hq xq j1' l1 nq
  have rad : S.RigidNG a d := by
    have dv : S.mem (S.F+c-(a+d)) := mem3 ⟨u-2,R,W-1,by omega,by omega,by omega,by
      simp only [Int.sub_mul,Int.one_mul] at EC ⊢; omega⟩
    obtain ⟨nc,nk⟩ := S.core119 t dv
    exact S.pairRigid119 ha hd hb (fun z hz => by have := cv1 z hz; omega)
      nd.2.2.1.2 nd.2.2.1.1 (Ne.symm nd.2.2.2) nc nk
      (fun n en => critPair ha.2.1 hd.2.1 hb.2.1 cb e2 (by omega) (by omega) (by omega) n en)
  exact S.exchangeRigid119 e rab rad rbd

/-- Same endpoint: singleton `ua`, a packet on `a,b` at `h2`, a packet on `b,d`
also at `h2` (orientation `(b,d,a)`).  Impossible. -/
theorem chainSame119 (e : S.Ex119 c k g a b d) {ra rb rd x1 y1 x2 y2 x3 y3 : Int}
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (e1 : ra*a=x1*b+y1*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b)
    {sa p q i j j' l' C T : Int} (ha' : S.ExternalNG g sa) (ga : S.Single (S.F+c-sa) a)
    (hp : S.ExternalNG g p)
    (xp : S.F+c-p=i*a+j*b) (i1 : 1≤i) (j1 : 1≤j) (np : ¬ S.Uses (S.F+c-p) d)
    (C0 : 0≤C) (Cy : C<y1) (cp : p=-a+(rb-1)*b+(y1-1)*d-C*d)
    (hq : S.ExternalNG g q)
    (xq : S.F+c-q=j'*b+l'*d) (j1' : 1≤j') (l1 : 1≤l') (nq : ¬ S.Uses (S.F+c-q) a)
    (T0 : 0≤T) (Tx : T<x2) (tq : q=-b+(rd-1)*d+(x2-1)*a-T*a) : False := by
  have f := e.frame
  have nd := f.nd
  simp at nd
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  have t := e.packet
  have mem3 : ∀ {w : Int}, Mem3 a b d w → S.mem w := fun h => S.memOfMem3 ha.1 hb.1 hd.1 h
  obtain ⟨s1,s2,s3⟩ := herzog ha.2.1 hb.2.1 hd.2.1 ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
  obtain ⟨u,R,W,u2,ur,R0,Rr,W0,Wr,eu,EC,capped⟩ :=
    S.oneCentral119 e p1 q1 p2 q2 p3 q3 e1 e2 e3 ha' ga
  obtain ⟨ei,eR,eW⟩ := S.armStep119 e ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 u2 ur R0 Rr W0 Wr EC
    capped hp xp i1 j1 np C0 Cy cp
  have jr : j'<rb := by
    apply Classical.byContradiction; intro z; apply nq
    show S.mem (S.F+c-q-a)
    exact mem3 ⟨x2-1,j'-rb,l'+y2,by omega,by omega,by omega,by
      simp only [Int.add_mul,Int.sub_mul,Int.one_mul]; omega⟩
  have lr : l'<rd := by
    apply Classical.byContradiction; intro z; apply nq
    show S.mem (S.F+c-q-a)
    exact mem3 ⟨x3-1,j'+y3,l'-rd,by omega,by omega,by omega,by
      simp only [Int.add_mul,Int.sub_mul,Int.one_mul]; omega⟩
  have K2 : S.F+c=(x2-1-T)*a+(j'-1)*b+(l'+rd-1)*d := by
    simp only [Int.sub_mul,Int.add_mul,Int.one_mul] at tq ⊢; omega
  obtain ⟨s,A,B,Cq⟩ := fiber ha.2.1 hb.2.1 hd.2.1 ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
    (i:=u-1) (j:=R) (l:=W) (i':=x2-1-T) (j':=j'-1) (l':=l'+rd-1) (EC.symm.trans K2)
    (by omega) (by omega) (by omega) (by omega)
  have s1' : s=1 := by
    rcases mulCases s rd cd.1 with h|h|h|h <;> omega
  subst s1'
  simp at A B Cq
  have cv1 : ∀ w, S.Atom w → w=a ∨ w=b ∨ w=d ∨ w=c ∨ w=k := fun z hz => by
    have := f.gen z hz; omega
  have rab := S.faceRigid119 t f.ha f.hx ha hb hd cv1 nd.2.2.1.1 nd.2.2.1.2 nd.2.2.2 hp xp i1 j1 np
  have rbd := S.faceRigid119 t f.ha f.hx hb hd ha (fun z hz => by have := cv1 z hz; omega)
    nd.2.2.2 (Ne.symm nd.2.2.1.1) (Ne.symm nd.2.2.1.2) hq xq j1' l1 nq
  have rad : S.RigidNG a d := by
    have dv : S.mem (S.F+c-(a+d)) := mem3 ⟨u-2,R,W-1,by omega,by omega,by omega,by
      simp only [Int.sub_mul,Int.one_mul] at EC ⊢; omega⟩
    obtain ⟨nc,nk⟩ := S.core119 t dv
    exact S.pairRigid119 ha hd hb (fun z hz => by have := cv1 z hz; omega)
      nd.2.2.1.2 nd.2.2.1.1 (Ne.symm nd.2.2.2) nc nk
      (fun n en => critPair ha.2.1 hd.2.1 hb.2.1 cb e2 (by omega) (by omega) (by omega) n en)
  exact S.exchangeRigid119 e rab rad rbd

end P20.NS
