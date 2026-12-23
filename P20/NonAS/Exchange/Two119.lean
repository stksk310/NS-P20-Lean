module

public import P20.NonAS.Exchange.Three119

@[expose] public section

namespace P20.Herzog

/-! Fiber of a capped level (E10 Doc 15 §2, without slot positions).
Two factorizations whose a- and b-coordinates differ by less than the critical
indices differ by an integer multiple of the third Herzog relation
`(α2, β2, -C_d)`. -/

theorem mulCases (t X : Int) (hX : 0<X) :
    (t ≤ -1 ∧ t*X ≤ -X) ∨ (t=0 ∧ t*X=0) ∨ (t=1 ∧ t*X=X) ∨ (2≤t ∧ 2*X ≤ t*X) := by
  rcases (show t ≤ -1 ∨ t=0 ∨ t=1 ∨ 2≤t by omega) with h|h|h|h
  · refine .inl ⟨h,?_⟩
    have := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hX); omega
  · subst h; simp
  · subst h; simp
  · refine .inr (.inr (.inr ⟨h,?_⟩))
    exact Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hX)

theorem mulStep {A B X : Int} (h : A+1 ≤ B) (hX : 0≤X) : A*X+X ≤ B*X := by
  have := Int.mul_le_mul_of_nonneg_right h hX
  rw [Int.add_mul,Int.one_mul] at this; exact this

theorem fiber {a b d ra rb rd x1 y1 x2 y2 x3 y3 : Int} (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (e1 : ra*a=x1*b+y1*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b)
    {i j l i' j' l' : Int} (h : i*a+j*b+l*d=i'*a+j'*b+l'*d)
    (bi : i-i'<ra) (bi' : i'-i<ra) (bj : j-j'<rb) (bj' : j'-j<rb) :
    ∃ t : Int, i-i'=t*x3 ∧ j-j'=t*y3 ∧ l-l'=-(t*rd) := by
  obtain ⟨s1,s2,s3⟩ := herzog ha hb hd ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
  obtain ⟨M,N,A,B,C⟩ := factorDiff2 ha hb hd ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 h
  rw [s1,Int.mul_add] at A
  rw [s2,Int.mul_add] at B
  have : M=N := by
    apply Classical.byContradiction; intro ne
    rcases (show N+1 ≤ M ∨ M+1 ≤ N by omega) with g|g
    · by_cases m1 : 1 ≤ M
      · have := mulStep g (Int.le_of_lt p2)
        have := mulStep (show (0:Int)+1 ≤ M by omega) (Int.le_of_lt p3)
        simp at this; omega
      · have := mulStep g (Int.le_of_lt p1)
        have := mulStep (show N+1 ≤ 0 by omega) (Int.le_of_lt q3)
        simp at this; omega
    · by_cases n1 : 1 ≤ N
      · have := mulStep g (Int.le_of_lt p1)
        have := mulStep (show (0:Int)+1 ≤ N by omega) (Int.le_of_lt q3)
        simp at this; omega
      · have := mulStep g (Int.le_of_lt p2)
        have := mulStep (show M+1 ≤ 0 by omega) (Int.le_of_lt p3)
        simp at this; omega
  subst this
  refine ⟨M,by omega,by omega,?_⟩
  rw [s3,Int.mul_add]; omega

/-- A pure multiple strictly below the critical index has no representation
using the other two generators: `v*b-a` and `v*b-d` are gaps of `⟨a,b,d⟩`. -/
theorem critGap {a b d rb v : Int} (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (cb : Crit b a d rb) (hv : v<rb) {w : Int} (hw : w=a ∨ w=d) :
    ¬ Mem3 a b d (v*b-w) := by
  rintro ⟨i,j,l,hi,hj,hl,e⟩
  have jv : j<v := by
    apply Classical.byContradiction; intro z
    have := Int.mul_le_mul_of_nonneg_right (show v ≤ j by omega) (Int.le_of_lt hb)
    have := Int.mul_nonneg hi (Int.le_of_lt ha)
    have := Int.mul_nonneg hl (Int.le_of_lt hd)
    rcases hw with h|h <;> subst h <;> omega
  apply cb.2.2 (v-j) (by omega) (by omega)
  rcases hw with h|h <;> subst h
  · exact ⟨i+1,l,by omega,hl,by rw [Int.sub_mul,Int.add_mul]; omega⟩
  · exact ⟨i,l+1,hi,by omega,by rw [Int.sub_mul,Int.add_mul (l:Int)]; omega⟩

/-- `x+y=n*z` forces the critical relation of `z` to be exactly `C_z z=x+y`. -/
theorem critPair {x y z rz X Y : Int} (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (cz : Crit z x y rz) (e : rz*z=X*x+Y*y) (hX : 1≤X) (hY : 1≤Y) (h3 : 3≤X+Y)
    (n : Int) (en : x+y=n*z) : False := by
  have n0 : 0<n := by
    apply Classical.byContradiction; intro h
    have := Int.mul_le_mul_of_nonneg_right (show n ≤ 0 by omega) (Int.le_of_lt hz)
    simp at this; omega
  have nr : rz ≤ n := by
    apply Classical.byContradiction; intro h
    exact cz.2.2 n n0 (by omega) ⟨1,1,by omega,by omega,by omega⟩
  have := Int.mul_le_mul_of_nonneg_right nr (Int.le_of_lt hz)
  have := mulStep (show (0:Int)+1 ≤ X by omega) (Int.le_of_lt hx)
  have := mulStep (show (0:Int)+1 ≤ Y by omega) (Int.le_of_lt hy)
  rcases (show 2 ≤ X ∨ 2 ≤ Y by omega) with g|g
  · have := mulStep (show (1:Int)+1 ≤ X by omega) (Int.le_of_lt hx); simp at *; omega
  · have := mulStep (show (1:Int)+1 ≤ Y by omega) (Int.le_of_lt hy); simp at *; omega

end P20.Herzog

namespace P20.NS
open P20.Herzog
variable (S : NS) {c k g a b d : Int}

/-- Two singleton externals on `a` and `b` fix the central factorization
`K=(u-1)a+(v-1)b+W d` with `W≥1` (E10 Doc 15 (6)-(8), (16)-(18)). -/
theorem twoCentral119 (e : S.Ex119 c k g a b d) {ra rb rd x1 y1 x2 y2 x3 y3 : Int}
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (e1 : ra*a=x1*b+y1*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b)
    {sa sb : Int} (ha' : S.ExternalNG g sa) (hb' : S.ExternalNG g sb)
    (ga : S.Single (S.F+c-sa) a) (gb : S.Single (S.F+c-sb) b) :
    ∃ u v W : Int, 2≤u ∧ u<ra ∧ 2≤v ∧ v<rb ∧ 1≤W ∧ sa=S.F+c-u*a ∧ sb=S.F+c-v*b ∧
      S.F+c=(u-1)*a+(v-1)*b+W*d ∧
      (∀ i j l : Int, 0≤i → 0≤j → 0≤l → S.F+c=i*a+j*b+l*d → i<u ∧ j<v) := by
  have f := e.frame
  have nd := f.nd
  simp at nd
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  have t := e.packet
  obtain ⟨ma,_,_⟩ := t.packet sa ha'
  obtain ⟨mb,_,_⟩ := t.packet sb hb'
  obtain ⟨u,u0,ur,eu⟩ := S.singleBelow119 ma ha hb hd (by omega) ga p1 q1 e1
  obtain ⟨v,v0,vr,ev⟩ := S.singleBelow119 mb hb ha hd (by omega) gb p2 q2 e2
  have nu : ¬ S.mem (S.F+c-u*a) := by rw [show S.F+c-u*a=sa by omega]; exact ha'.1.1.1
  have nv : ¬ S.mem (S.F+c-v*b) := by rw [show S.F+c-v*b=sb by omega]; exact hb'.1.1.1
  have yu : S.mem (S.F+c-(u-1)*a) := by
    rw [Int.sub_mul,Int.one_mul,show S.F+c-(u*a-a)=sa+a by omega]; exact ha'.1.1.2 _ ha.1 ha.2.1
  have yv : S.mem (S.F+c-(v-1)*b) := by
    rw [Int.sub_mul,Int.one_mul,show S.F+c-(v*b-b)=sb+b by omega]; exact hb'.1.1.2 _ hb.1 hb.2.1
  have u2 : 2≤u := by
    apply Classical.byContradiction; intro z
    rcases (show u=0 ∨ u=1 by omega) with h|h <;> subst h
    · simp at eu; have := (t.packet sa ha').2.1; omega
    · exact (t.packet sa ha').2.2 (by rw [eu]; simpa using ha)
  have v2 : 2≤v := by
    apply Classical.byContradiction; intro z
    rcases (show v=0 ∨ v=1 by omega) with h|h <;> subst h
    · simp at ev; have := (t.packet sb hb').2.1; omega
    · exact (t.packet sb hb').2.2 (by rw [ev]; simpa using hb)
  have capped : ∀ i j l : Int, 0≤i → 0≤j → 0≤l → S.F+c=i*a+j*b+l*d → i<u ∧ j<v := by
    intro i j l hi hj hl h
    refine ⟨?_,?_⟩
    · apply Classical.byContradiction; intro z; apply nu
      have := S.memOfMem3 ha.1 hb.1 hd.1 ⟨i-u,j,l,by omega,hj,hl,rfl⟩
      exact S.via this (by rw [Int.sub_mul]; omega)
    · apply Classical.byContradiction; intro z; apply nv
      have := S.memOfMem3 ha.1 hb.1 hd.1 ⟨i,j-v,l,hi,by omega,hl,rfl⟩
      exact S.via this (by rw [Int.sub_mul]; omega)
  have free : ∀ {y : Int}, S.mem (S.F+c-y) → S.mem y → Mem3 a b d (S.F+c-y) := by
    intro y hy sy
    have := S.core119 t (y:=S.F+c-y) (by rw [show S.F+c-(S.F+c-y)=y by omega]; exact sy)
    exact S.residualMem119 f hy this.1 this.2
  obtain ⟨ia,ja,la,hia,hja,hla,Ea⟩ := free yu (S.intMul119 ha.1 (show 0≤u-1 by omega))
  obtain ⟨ib,jb,lb,hib,hjb,hlb,Eb⟩ := free yv (S.intMul119 hb.1 (show 0≤v-1 by omega))
  have Ea' : S.F+c=(ia+(u-1))*a+ja*b+la*d := by rw [Int.add_mul]; omega
  have Eb' : S.F+c=ib*a+(jb+(v-1))*b+lb*d := by rw [Int.add_mul (jb:Int)]; omega
  have c1 := capped _ _ _ (by omega) hja hla Ea'
  have c2 := capped _ _ _ hib (by omega) hlb Eb'
  have ia0 : ia=0 := by omega
  have jb0 : jb=0 := by omega
  subst ia0 jb0
  simp at Ea' Eb'
  obtain ⟨s,A,B,_⟩ := fiber ha.2.1 hb.2.1 hd.2.1 ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
    (i:=u-1) (j:=ja) (l:=la) (i':=ib) (j':=v-1) (l':=lb) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have s0 : s=0 := by
    rcases mulCases s x3 p3 with h|h|h|h <;> rcases mulCases s y3 q3 with h'|h'|h'|h' <;> omega
  subst s0
  simp at A B
  have ja1 : ja=v-1 := by omega
  subst ja1
  refine ⟨u,v,la,u2,ur,v2,vr,?_,by omega,by omega,Ea',capped⟩
  -- W ≥ 1 : two singleton returns cannot sum to K
  apply Classical.byContradiction; intro z
  have w0 : la=0 := by omega
  subst w0
  simp at Ea'
  simp only [Int.sub_mul,Int.one_mul] at Ea'
  have m1 : S.mem (sa+b) := ha'.1.1.2 _ hb.1 hb.2.1
  have m2 : S.mem (S.F+c-(sa+b)) := by
    rw [show S.F+c-(sa+b)=sb+a by omega]
    exact hb'.1.1.2 _ ha.1 ha.2.1
  have := S.core119 t m2
  have r := S.residualMem119 f m1 this.1 this.2
  apply critGap ha.2.1 hb.2.1 hd.2.1 cb vr (w:=a) (.inl rfl)
  rw [show v*b-a=sa+b by omega]
  exact r

/-- Two singleton externals on `a`,`b` and a third external whose packet lies on
the face `a,d` are impossible in the exchange setting (E10 Doc 15, every
residual gcd, no slot positions). -/
theorem twoOneAD119 (e : S.Ex119 c k g a b d) {ra rb rd x1 y1 x2 y2 x3 y3 : Int}
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (e1 : ra*a=x1*b+y1*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b)
    {sa sb p x l : Int} (ha' : S.ExternalNG g sa) (hb' : S.ExternalNG g sb)
    (ga : S.Single (S.F+c-sa) a) (gb : S.Single (S.F+c-sb) b)
    (hp : S.ExternalNG g p) (xp : S.F+c-p=x*a+l*d) (x1' : 1≤x) (l1 : 1≤l)
    (nb : ¬ S.Uses (S.F+c-p) b) (rad : S.RigidNG a d) : False := by
  have f := e.frame
  have nd := f.nd
  simp at nd
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  have t := e.packet
  have cv1 : ∀ w, S.Atom w → w=a ∨ w=b ∨ w=d ∨ w=c ∨ w=k := fun z hz => by
    have := f.gen z hz; omega
  have cv2 : ∀ w, S.Atom w → w=b ∨ w=d ∨ w=a ∨ w=c ∨ w=k := fun z hz => by
    have := f.gen z hz; omega
  obtain ⟨s1,s2,s3⟩ := herzog ha.2.1 hb.2.1 hd.2.1 ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
  obtain ⟨u,v,W,u2,ur,v2,vr,W1,eu,ev,EC,capped⟩ :=
    S.twoCentral119 e ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 ha' hb' ga gb
  have EC2 : S.F+c=u*a-a+(v*b-b)+W*d := by rw [EC]; simp only [Int.sub_mul,Int.one_mul]
  have free : ∀ {y : Int}, S.mem (S.F+c-y) → S.mem y → Mem3 a b d y := by
    intro y hy sy
    have := S.core119 t hy
    exact S.residualMem119 f sy this.1 this.2
  have pgap : ¬ S.mem p := hp.1.1.1
  have mem3 : ∀ {w : Int}, Mem3 a b d w → S.mem w := fun h => S.memOfMem3 ha.1 hb.1 hd.1 h
  -- the returns p+a and p+d
  obtain ⟨i1,j1,m1,hi1,hj1,hm1,E1⟩ := free (y:=p+a)
    (mem3 ⟨x-1,0,l,by omega,by omega,by omega,by rw [Int.sub_mul]; omega⟩) (hp.1.1.2 _ ha.1 ha.2.1)
  obtain ⟨i2,j2,m2,hi2,hj2,hm2,E2⟩ := free (y:=p+d)
    (mem3 ⟨x,0,l-1,by omega,by omega,by omega,by rw [Int.sub_mul (l:Int)]; omega⟩) (hp.1.1.2 _ hd.1 hd.2.1)
  have i10 : i1=0 := by
    apply Classical.byContradiction; intro z; apply pgap
    exact mem3 ⟨i1-1,j1,m1,by omega,hj1,hm1,by rw [Int.sub_mul]; omega⟩
  have m20 : m2=0 := by
    apply Classical.byContradiction; intro z; apply pgap
    exact mem3 ⟨i2,j2,m2-1,hi2,hj2,by omega,by rw [Int.sub_mul (m2:Int)]; omega⟩
  subst i10 m20
  simp at E1 E2
  have lr : l<rd := by
    apply Classical.byContradiction; intro z; apply nb
    show S.mem (S.F+c-p-b)
    exact mem3 ⟨x+x3,y3-1,l-rd,by omega,by omega,by omega,by
      rw [Int.add_mul,Int.sub_mul,Int.sub_mul]; rw [xp]; omega⟩
  have m1r : m1<rd := by
    apply Classical.byContradiction; intro z; apply pgap
    exact mem3 ⟨x3-1,j1+y3,m1-rd,by omega,by omega,by omega,by
      rw [Int.sub_mul,Int.add_mul (j1:Int),Int.sub_mul (m1:Int)]; omega⟩
  -- F2 = x a + (l-1) d + (p+d)
  have F2 : S.F+c=(x+i2)*a+j2*b+(l-1)*d := by
    rw [Int.add_mul,Int.sub_mul (l:Int)]; omega
  have c2 := capped _ _ _ (by omega) hj2 (by omega) F2
  obtain ⟨s,A,B,C⟩ := fiber ha.2.1 hb.2.1 hd.2.1 ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
    (i:=u-1) (j:=v-1) (l:=W) (i':=x+i2) (j':=j2) (l':=l-1) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have s0 : s=0 := by
    rcases mulCases s x3 p3 with h|h|h|h <;> rcases mulCases s rd cd.1 with h'|h'|h'|h' <;> omega
  subst s0
  simp at A B C
  -- F1 = (x-1) a + l d + (p+a)
  have F1 : S.F+c=(x-1)*a+j1*b+(l+m1)*d := by
    rw [Int.sub_mul,Int.add_mul (l:Int)]; omega
  have c1 := capped _ _ _ (by omega) hj1 (by omega) F1
  obtain ⟨s',A',B',C'⟩ := fiber ha.2.1 hb.2.1 hd.2.1 ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
    (i:=u-1) (j:=v-1) (l:=W) (i':=x-1) (j':=j1) (l':=l+m1) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have s1' : s'=1 := by
    rcases mulCases s' rd cd.1 with h|h|h|h <;> omega
  subst s1'
  simp at A' B' C'
  -- α2 ≥ 2 : otherwise p+b and sb+d are returns summing to K
  have x32 : 2≤x3 := by
    apply Classical.byContradiction; intro z
    have x31 : x3=1 := by omega
    subst x31
    have xa : x*a=u*a-a := by rw [show x=u-1 by omega,Int.sub_mul,Int.one_mul]
    have wd : W*d=l*d-d := by rw [show W=l-1 by omega,Int.sub_mul,Int.one_mul]
    have m2 : S.mem (S.F+c-(p+b)) := by
      rw [show S.F+c-(p+b)=sb+d by omega]
      exact hb'.1.1.2 _ hd.1 hd.2.1
    have r := free m2 (hp.1.1.2 _ hb.1 hb.2.1)
    apply critGap ha.2.1 hb.2.1 hd.2.1 cb vr (w:=d) (.inr rfl)
    rw [show v*b-d=p+b by omega]
    exact r
  have x12 : 2≤x1 := by omega
  have nm : ∀ {x y z rz X Y : Int}, 0<x → 0<y → 0<z → Crit z x y rz → rz*z=X*x+Y*y →
      1≤X → 1≤Y → 3≤X+Y → ∀ n : Nat, x+y≠(n:Int)*z :=
    fun hx hy hz cz ez hX hY h3 n en => critPair hx hy hz cz ez hX hY h3 n en
  have rab : S.RigidNG a b := by
    have dv : S.mem (S.F+c-(a+b)) := mem3 ⟨u-2,v-2,W,by omega,by omega,by omega,by
      simp only [Int.sub_mul]; omega⟩
    obtain ⟨nc,nk⟩ := S.core119 t dv
    exact S.pairRigid119 ha hb hd cv1 nd.2.2.1.1 nd.2.2.1.2 nd.2.2.2 nc nk
      (nm ha.2.1 hb.2.1 hd.2.1 cd e3 (by omega) (by omega) (by omega))
  have rbd : S.RigidNG b d := by
    have dv : S.mem (S.F+c-(b+d)) := mem3 ⟨u-1,v-2,W-1,by omega,by omega,by omega,by
      simp only [Int.sub_mul,Int.one_mul]; omega⟩
    obtain ⟨nc,nk⟩ := S.core119 t dv
    exact S.pairRigid119 hb hd ha cv2 nd.2.2.2 (Ne.symm nd.2.2.1.1) (Ne.symm nd.2.2.1.2) nc nk
      (nm hb.2.1 hd.2.1 ha.2.1 ca e1 (by omega) (by omega) (by omega))
  exact S.exchangeRigid119 e rab rad rbd

/-- Two singletons on `a`,`b` cancel every packet on the face `a,b`
(E10 §4.1 singleton cancellation, via the fiber; every residual gcd). -/
theorem twoOneAB119 (e : S.Ex119 c k g a b d) {ra rb rd x1 y1 x2 y2 x3 y3 : Int}
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (e1 : ra*a=x1*b+y1*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b)
    {sa sb p x j : Int} (ha' : S.ExternalNG g sa) (hb' : S.ExternalNG g sb)
    (ga : S.Single (S.F+c-sa) a) (gb : S.Single (S.F+c-sb) b)
    (hp : S.ExternalNG g p) (xp : S.F+c-p=x*a+j*b) (x1' : 1≤x) (j1 : 1≤j) : False := by
  have f := e.frame
  have nd := f.nd
  simp at nd
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  have t := e.packet
  obtain ⟨u,v,W,u2,ur,v2,vr,W1,eu,ev,EC,capped⟩ :=
    S.twoCentral119 e ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 ha' hb' ga gb
  have free : ∀ {y : Int}, S.mem (S.F+c-y) → S.mem y → Mem3 a b d y := by
    intro y hy sy
    have := S.core119 t hy
    exact S.residualMem119 f sy this.1 this.2
  have pgap : ¬ S.mem p := hp.1.1.1
  have mem3 : ∀ {w : Int}, Mem3 a b d w → S.mem w := fun h => S.memOfMem3 ha.1 hb.1 hd.1 h
  obtain ⟨i1,j1',m1,hi1,hj1,hm1,E1⟩ := free (y:=p+a)
    (mem3 ⟨x-1,j,0,by omega,by omega,by omega,by rw [Int.sub_mul]; omega⟩) (hp.1.1.2 _ ha.1 ha.2.1)
  obtain ⟨i2,j2,m2,hi2,hj2,hm2,E2⟩ := free (y:=p+b)
    (mem3 ⟨x,j-1,0,by omega,by omega,by omega,by rw [Int.sub_mul (j:Int)]; omega⟩) (hp.1.1.2 _ hb.1 hb.2.1)
  have i10 : i1=0 := by
    apply Classical.byContradiction; intro z; apply pgap
    exact mem3 ⟨i1-1,j1',m1,by omega,hj1,hm1,by rw [Int.sub_mul]; omega⟩
  subst i10
  simp at E1
  have m1r : m1<rd := by
    apply Classical.byContradiction; intro z; apply pgap
    exact mem3 ⟨x3-1,j1'+y3,m1-rd,by omega,by omega,by omega,by
      rw [Int.sub_mul,Int.add_mul (j1':Int),Int.sub_mul (m1:Int)]; omega⟩
  have F2 : S.F+c=(x+i2)*a+(j-1+j2)*b+m2*d := by
    rw [Int.add_mul,Int.add_mul (j-1),Int.sub_mul (j:Int)]; omega
  have c2 := capped _ _ _ (by omega) (by omega) hm2 F2
  have F1 : S.F+c=(x-1)*a+(j+j1')*b+m1*d := by
    rw [Int.sub_mul,Int.add_mul (j:Int)]; omega
  have c1 := capped _ _ _ (by omega) (by omega) hm1 F1
  obtain ⟨s,A,B,C⟩ := fiber ha.2.1 hb.2.1 hd.2.1 ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
    (i:=u-1) (j:=v-1) (l:=W) (i':=x-1) (j':=j+j1') (l':=m1) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  rcases mulCases s x3 p3 with h|h|h|h <;> rcases mulCases s rd cd.1 with h'|h'|h'|h' <;> omega

end P20.NS

namespace P20.NS
open P20.Herzog
variable (S : NS) {c k g a b d : Int}

/-- The residual atoms `a` and `b` may be exchanged in the exchange setting. -/
theorem exFlip119 (e : S.Ex119 c k g a b d) : S.Ex119 c k g b a d :=
  S.exSwap119 (S.exRot119 e)

/-- Mirror of `twoOneAD119`: the third packet on the face `b,d`. -/
theorem twoOneBD119 (e : S.Ex119 c k g a b d) {ra rb rd x1 y1 x2 y2 x3 y3 : Int}
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (e1 : ra*a=x1*b+y1*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b)
    {sa sb p j l : Int} (ha' : S.ExternalNG g sa) (hb' : S.ExternalNG g sb)
    (ga : S.Single (S.F+c-sa) a) (gb : S.Single (S.F+c-sb) b)
    (hp : S.ExternalNG g p) (xp : S.F+c-p=j*b+l*d) (j1 : 1≤j) (l1 : 1≤l)
    (na : ¬ S.Uses (S.F+c-p) a) (rbd : S.RigidNG b d) : False :=
  S.twoOneAD119 (S.exFlip119 e) cb ca (critSwap cd) p2 q2 p1 q1 q3 p3 e2 e1
    (by rw [e3]; omega) hb' ha' gb ga hp xp j1 l1 na rbd

end P20.NS
