module

public import P20.NonAS.Exchange.Two119

@[expose] public section

namespace P20.NS
open P20.Herzog
variable (S : NS) {c k g a b d : Int}

/-! Doubled faces (E10 Doc 7 §2, Doc 28 §2) and the general face-rigidity of a
mixed packet.  A packet with a mixed factorization on a face, not using the third
residual atom, makes that face pair rigid; no uniqueness of the packet is needed. -/

/-- A positive element of `S` uses some atom. -/
theorem someUse119 {v : Int} (hv : S.mem v) (h0 : 0<v) : ∃ z, S.Atom z ∧ S.Uses v z := by
  obtain ⟨w,hw,e⟩ := S.factor hv
  cases w with
  | nil => simp at e; omega
  | cons z w =>
    have az := hw z (by simp)
    exact ⟨z,az,(S.fullSupport az).mpr ⟨z::w,⟨hw,e⟩,by simp⟩⟩

/-- Face rigidity: an external packet `i x + j y` (`i,j≥1`) that does not use the
third residual atom `z` makes `x+y` rigid. -/
theorem faceRigid119 (t : S.PacketNG c k g) {x y z p i j : Int}
    (hc : S.Atom c) (hk : S.Atom k) (hx : S.Atom x) (hy : S.Atom y) (hz : S.Atom z)
    (cover : ∀ w, S.Atom w → w=x ∨ w=y ∨ w=z ∨ w=c ∨ w=k)
    (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (hp : S.ExternalNG g p) (xv : S.F+c-p=i*x+j*y) (i1 : 1≤i) (j1 : 1≤j)
    (nz : ¬ S.Uses (S.F+c-p) z) : S.RigidNG x y := by
  have m : S.mem (S.F+c-p-(x+y)) := by
    have := S.add (S.intMul119 hx.1 (show 0≤i-1 by omega)) (S.intMul119 hy.1 (show 0≤j-1 by omega))
    exact S.via this (by simp only [Int.sub_mul,Int.one_mul]; omega)
  have tr : ∀ {w : Int}, S.Atom w → S.Uses (x+y) w → S.Uses (S.F+c-p) w := by
    intro w hw u
    exact S.via (S.add m u) (by omega)
  have nc : ¬ S.Uses (x+y) c := fun u => (t.deletion p hp c hc (tr hc u)).1 rfl
  have nk : ¬ S.Uses (x+y) k := fun u => (t.deletion p hp k hk (tr hk u)).2.1 rfl
  apply S.pairRigid119 hx hy hz cover xy xz yz nc nk
  intro n en
  apply nz
  show S.mem (S.F+c-p-z)
  have n1 : 1≤(n:Int) := by
    apply Classical.byContradiction; intro h
    have : (n:Int)=0 := by omega
    have h0 : (n:Int)*z=0 := by rw [this]; simp
    have := hx.2.1; have := hy.2.1; omega
  have := S.add (S.add (S.intMul119 hx.1 (show 0≤i-1 by omega)) (S.intMul119 hy.1 (show 0≤j-1 by omega)))
    (S.intMul119 hz.1 (show 0≤(n:Int)-1 by omega))
  exact S.via this (by simp only [Int.sub_mul,Int.one_mul]; omega)

/-- Doubled face, normalized: one external on each endpoint line of the face
`a,b`.  The lines are synchronized (`λ=μ`); for `λ≥1` all three pairs become
rigid, and for `λ=0` both endpoints are occupied and no third external fits. -/
theorem dblCore119 (e : S.Ex119 c k g a b d) {ra rb rd x1 y1 x2 y2 x3 y3 : Int}
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (e1 : ra*a=x1*b+y1*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b)
    {p q i j u v lam mu : Int} (hp : S.ExternalNG g p) (hq : S.ExternalNG g q)
    (xp : S.F+c-p=i*a+j*b) (i1 : 1≤i) (j1 : 1≤j) (np : ¬ S.Uses (S.F+c-p) d)
    (xq : S.F+c-q=u*a+v*b) (u1 : 1≤u) (v1 : 1≤v) (nq : ¬ S.Uses (S.F+c-q) d)
    (l0 : 0≤lam) (ly : lam<y2) (lp : p=-a+(x1-1)*b+(rd-1)*d-lam*d)
    (m0 : 0≤mu) (my : mu<y1) (mq : q=-a+(rb-1)*b+(y1-1)*d-mu*d)
    {r : Int} (hr : S.ExternalNG g r) (rp : r≠p) (rq : r≠q) : False := by
  have f := e.frame
  have nd := f.nd
  simp at nd
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  have t := e.packet
  have mem3 : ∀ {w : Int}, Mem3 a b d w → S.mem w := fun h => S.memOfMem3 ha.1 hb.1 hd.1 h
  obtain ⟨s1,s2,s3⟩ := herzog ha.2.1 hb.2.1 hd.2.1 ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
  obtain ⟨⟨f2,f3⟩,⟨g2,g3⟩⟩ := endpoints ha.2.1 hb.2.1 hd.2.1 ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
  -- critical bounds on the packet coordinates
  have ir : i<ra := by
    apply Classical.byContradiction; intro z; apply np
    show S.mem (S.F+c-p-d)
    exact mem3 ⟨i-ra,j+x1,y1-1,by omega,by omega,by omega,by
      rw [Int.sub_mul,Int.add_mul (j:Int),Int.sub_mul (y1:Int)]; rw [xp]; omega⟩
  have jr : j<rb := by
    apply Classical.byContradiction; intro z; apply np
    show S.mem (S.F+c-p-d)
    exact mem3 ⟨i+x2,j-rb,y2-1,by omega,by omega,by omega,by
      rw [Int.add_mul,Int.sub_mul (j:Int),Int.sub_mul (y2:Int)]; rw [xp]; omega⟩
  have ur : u<ra := by
    apply Classical.byContradiction; intro z; apply nq
    show S.mem (S.F+c-q-d)
    exact mem3 ⟨u-ra,v+x1,y1-1,by omega,by omega,by omega,by
      rw [Int.sub_mul,Int.add_mul (v:Int),Int.sub_mul (y1:Int)]; rw [xq]; omega⟩
  have vr : v<rb := by
    apply Classical.byContradiction; intro z; apply nq
    show S.mem (S.F+c-q-d)
    exact mem3 ⟨u+x2,v-rb,y2-1,by omega,by omega,by omega,by
      rw [Int.add_mul,Int.sub_mul (v:Int),Int.sub_mul (y2:Int)]; rw [xq]; omega⟩
  -- the two factorizations of K
  have K1 : S.F+c=(i-1)*a+(j+x1-1)*b+(rd-1-lam)*d := by
    simp only [Int.sub_mul,Int.add_mul,Int.one_mul]; simp only [Int.sub_mul,Int.one_mul] at lp; omega
  have K2 : S.F+c=(u-1)*a+(v+rb-1)*b+(y1-1-mu)*d := by
    simp only [Int.sub_mul,Int.add_mul,Int.one_mul]; simp only [Int.sub_mul,Int.one_mul] at mq; omega
  obtain ⟨M,N,A,B,C⟩ := factorDiff2 ha.2.1 hb.2.1 hd.2.1 ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
    (K1.symm.trans K2)
  rw [s1,Int.mul_add] at A
  rw [s2,Int.mul_add] at B
  rw [s3] at C
  have MN : M=0 ∧ N=-1 := by
    rcases (show N+1 ≤ M ∨ M+1 ≤ N ∨ M=N by omega) with g|g|g
    · by_cases m1 : 1 ≤ M
      · have := mulStep g (Int.le_of_lt p2)
        have := mulStep (show (0:Int)+1 ≤ M by omega) (Int.le_of_lt p3)
        simp at this; omega
      · by_cases n2 : N ≤ -2
        · have := mulStep g (Int.le_of_lt p1)
          have := mulStep (show N+1 ≤ -1 by omega) (Int.le_of_lt q3)
          omega
        · omega
    · by_cases n1 : 1 ≤ N
      · have := mulStep g (Int.le_of_lt p1)
        have := mulStep (show (0:Int)+1 ≤ N by omega) (Int.le_of_lt q3)
        simp at this; omega
      · have := mulStep g (Int.le_of_lt p2)
        have := mulStep (show M+1 ≤ 0 by omega) (Int.le_of_lt p3)
        simp at this; omega
    · subst g
      rcases mulCases M y1 q1 with h|h|h|h <;> rcases mulCases M y2 q2 with h'|h'|h'|h' <;> omega
  obtain ⟨M0,N1⟩ := MN
  subst M0 N1
  simp at A B C
  have lm : lam=mu := by omega
  subst lm
  have cv1 : ∀ w, S.Atom w → w=a ∨ w=b ∨ w=d ∨ w=c ∨ w=k := fun z hz => by
    have := f.gen z hz; omega
  by_cases l1 : 1 ≤ lam
  · -- nonendpoint lines: all three pairs rigid
    have rab := S.faceRigid119 t f.ha f.hx ha hb hd cv1 nd.2.2.1.1 nd.2.2.1.2 nd.2.2.2 hp xp i1 j1 np
    have nm : ∀ {x y z rz X Y : Int}, 0<x → 0<y → 0<z → Crit z x y rz → rz*z=X*x+Y*y →
        1≤X → 1≤Y → 3≤X+Y → ∀ n : Nat, x+y≠(n:Int)*z :=
      fun hx hy hz cz ez hX hY h3 n en => critPair hx hy hz cz ez hX hY h3 n en
    have rad : S.RigidNG a d := by
      have dv : S.mem (S.F+c-(a+d)) := mem3 ⟨i-2,j+x1-1,rd-2-lam,by omega,by omega,by omega,by
        simp only [Int.sub_mul,Int.add_mul,Int.one_mul] at K1 ⊢; omega⟩
      obtain ⟨nc,nk⟩ := S.core119 t dv
      exact S.pairRigid119 ha hd hb (fun z hz => by have := cv1 z hz; omega)
        nd.2.2.1.2 nd.2.2.1.1 (Ne.symm nd.2.2.2) nc nk
        (nm ha.2.1 hd.2.1 hb.2.1 cb e2
          (by omega) (by omega) (by omega))
    have rbd : S.RigidNG b d := by
      have dv : S.mem (S.F+c-(b+d)) := mem3 ⟨i-1,j+x1-2,rd-2-lam,by omega,by omega,by omega,by
        simp only [Int.sub_mul,Int.add_mul,Int.one_mul] at K1 ⊢; omega⟩
      obtain ⟨nc,nk⟩ := S.core119 t dv
      exact S.pairRigid119 hb hd ha (fun z hz => by have := cv1 z hz; omega)
        nd.2.2.2 (Ne.symm nd.2.2.1.1) (Ne.symm nd.2.2.1.2) nc nk
        (nm hb.2.1 hd.2.1 ha.2.1 ca e1 (by omega) (by omega) (by omega))
    exact S.exchangeRigid119 e rab rad rbd
  -- both endpoints occupied: p = h1, q = h2
  have l00 : lam=0 := by omega
  subst l00
  have pf := fun {w : Int} (h : S.ExternalNG g w) => h.1.1
  have xr := t.packet r hr
  have del := t.deletion r hr
  -- any two-axis packet completes along the third axis onto an occupied endpoint
  have onLine : ∀ {z h : Int}, S.Atom z → (h=p ∨ h=q) → ∀ l : Int, 0≤l → r=h-l*z → False := by
    intro z h hz hh l l0' e'
    have hp' : S.PF (h-0*z) := by
      simp; rcases hh with h'|h' <;> subst h' <;> first | exact pf hp | exact pf hq
    have hr' : S.PF (h-l*z) := by rw [← e']; exact pf hr
    have := S.lineOne119 hz.1 hp' hr'
    have := hz.2.1
    rcases (show l=0 ∨ 1≤l by omega) with h'|h'
    · subst h'; simp at e'; rcases hh with h''|h'' <;> subst h'' <;> omega
    · have := Int.mul_le_mul_of_nonneg_right h' (Int.le_of_lt hz.2.1); simp at *; omega
  have only : ∀ {z : Int}, S.Atom z → S.Uses (S.F+c-r) z → z=a ∨ z=b ∨ z=d := by
    intro z hz uz
    have := del z hz uz
    rcases cv1 z hz with h|h|h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact (this.1 h).elim
    · exact (this.2.1 h).elim
  by_cases ua : S.Uses (S.F+c-r) a <;> by_cases ub : S.Uses (S.F+c-r) b
  · rcases S.slotExternal119 e ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 hr ua ub with
        ⟨l,l0',_,el⟩|⟨l,l0',_,el⟩
    · exact onLine hd (.inl rfl) l l0' (by omega)
    · exact onLine hd (.inr rfl) l l0' (by omega)
  · by_cases ud : S.Uses (S.F+c-r) d
    · -- a and d : the face a,d in the orientation (a,d,b)
      rcases S.slotExternal119 (S.exSwap119 e) (critSwap ca) cd cb q1 p1 p3 q3 p2 q2
        (by omega) e3 (by omega) hr ua ud with ⟨l,l0',_,el⟩|⟨l,l0',_,el⟩
      · exact onLine hb (.inr rfl) l l0' (by omega)
      · exact onLine hb (.inl rfl) l l0' (by omega)
    · -- a only : a singleton cancels the slot (ab,h1)
      have sg : S.Single (S.F+c-r) a := by
        intro z hz uz
        rcases only hz uz with h|h|h
        · exact h
        · exact (ub (h ▸ uz)).elim
        · exact (ud (h ▸ uz)).elim
      exact S.cancelSingleton119 e ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 hr sg (p:=p) (l:=0) q2
        (by omega)
        (by show S.mem (S.F+c-p-b-a)
            exact mem3 ⟨i-1,j-1,0,by omega,by omega,by omega,by
              simp only [Int.sub_mul,Int.one_mul]; omega⟩)
  · by_cases ud : S.Uses (S.F+c-r) d
    · -- b and d : the face b,d in the orientation (b,d,a)
      rcases S.slotExternal119 (S.exRot119 e) (critSwap cb) (critSwap cd) ca q2 p2 q3 p3 p1 q1
        (by omega) (by omega) e1 hr ub ud with ⟨l,l0',_,el⟩|⟨l,l0',_,el⟩
      · exact onLine ha (.inl rfl) l l0' (by omega)
      · exact onLine ha (.inr rfl) l l0' (by omega)
    · -- b only : by the flip a ↔ b, a b-singleton cancels the slot (ab,h2)
      have sg : S.Single (S.F+c-r) b := by
        intro z hz uz
        rcases only hz uz with h|h|h
        · exact (ua (h ▸ uz)).elim
        · exact h
        · exact (ud (h ▸ uz)).elim
      exact S.cancelSingleton119 (S.exFlip119 e) cb ca (critSwap cd) p2 q2 p1 q1 q3 p3 e2 e1
        (by omega) hr sg (p:=q) (l:=0) q1
        (by omega)
        (by show S.mem (S.F+c-q-a-b)
            exact mem3 ⟨u-1,v-1,0,by omega,by omega,by omega,by
              simp only [Int.sub_mul,Int.one_mul]; omega⟩)
  · by_cases ud : S.Uses (S.F+c-r) d
    · -- d only : the d-cap contradicts the factorization K1
      have sg : S.Single (S.F+c-r) d := by
        intro z hz uz
        rcases only hz uz with h|h|h
        · exact (ua (h ▸ uz)).elim
        · exact (ub (h ▸ uz)).elim
        · exact h
      obtain ⟨w,w0,wr,ew⟩ := S.singleBelow119 xr.1 hd ha hb (by omega) sg p3 q3 e3
      apply hr.1.1.1
      have : r=(i-1)*a+(j+x1-1)*b+(rd-1-w)*d := by
        simp only [Int.sub_mul,Int.add_mul,Int.one_mul] at K1 ⊢; omega
      rw [this]
      exact mem3 ⟨i-1,j+x1-1,rd-1-w,by omega,by omega,by omega,rfl⟩
    · -- uses nothing : impossible for a positive packet
      obtain ⟨z,hz,uz⟩ := S.someUse119 xr.1 xr.2.1
      rcases only hz uz with h|h|h
      · exact ua (h ▸ uz)
      · exact ub (h ▸ uz)
      · exact ud (h ▸ uz)

end P20.NS

namespace P20.NS
open P20.Herzog
variable (S : NS) {c k g a b d : Int}

/-- Doubled face: two distinct externals whose packets are mixed on the face
`a,b` (and do not use `d`), together with any third external, are impossible
in the exchange setting.  Every residual gcd; E10 Doc 7 §2 and Doc 28 §2. -/
theorem doubledAB119 (e : S.Ex119 c k g a b d) {ra rb rd x1 y1 x2 y2 x3 y3 : Int}
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (e1 : ra*a=x1*b+y1*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b)
    {p q i j u v r : Int} (hp : S.ExternalNG g p) (hq : S.ExternalNG g q) (pq : p≠q)
    (xp : S.F+c-p=i*a+j*b) (i1 : 1≤i) (j1 : 1≤j) (np : ¬ S.Uses (S.F+c-p) d)
    (xq : S.F+c-q=u*a+v*b) (u1 : 1≤u) (v1 : 1≤v) (nq : ¬ S.Uses (S.F+c-q) d)
    (hr : S.ExternalNG g r) (rp : r≠p) (rq : r≠q) : False := by
  have f := e.frame
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  have mem3 : ∀ {w : Int}, Mem3 a b d w → S.mem w := fun h => S.memOfMem3 ha.1 hb.1 hd.1 h
  have use : ∀ {w x y : Int}, S.F+c-w=x*a+y*b → 1≤x → 1≤y →
      S.Uses (S.F+c-w) a ∧ S.Uses (S.F+c-w) b := by
    intro w x y h x1' y1'
    refine ⟨?_,?_⟩
    · show S.mem (S.F+c-w-a)
      exact mem3 ⟨x-1,y,0,by omega,by omega,by omega,by simp only [Int.sub_mul,Int.one_mul]; omega⟩
    · show S.mem (S.F+c-w-b)
      exact mem3 ⟨x,y-1,0,by omega,by omega,by omega,by simp only [Int.sub_mul,Int.one_mul]; omega⟩
  obtain ⟨pa,pb⟩ := use xp i1 j1
  obtain ⟨qa,qb⟩ := use xq u1 v1
  have same : ∀ {h l l' : Int}, 0≤l → 0≤l' → p=h-l*d → q=h-l'*d → False := by
    intro h l l' _ _ el el'
    have := S.lineOne119 hd.1 (h:=h) (l:=l) (l':=l') (by rw [← el]; exact hp.1.1)
      (by rw [← el']; exact hq.1.1)
    omega
  rcases S.slotExternal119 e ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 hp pa pb with
      ⟨l,l0,ly,el⟩|⟨l,l0,ly,el⟩ <;>
    rcases S.slotExternal119 e ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 hq qa qb with
      ⟨l',l0',ly',el'⟩|⟨l',l0',ly',el'⟩
  · exact same l0 l0' el el'
  · exact S.dblCore119 e ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 hp hq xp i1 j1 np xq u1 v1 nq
      l0 ly el l0' ly' el' hr rp rq
  · exact S.dblCore119 e ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 hq hp xq u1 v1 nq xp i1 j1 np
      l0' ly' el' l0 ly el hr rq rp
  · exact same l0 l0' el el'

end P20.NS
