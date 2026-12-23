module

public import P20.NonAS.Exchange.Slot119

@[expose] public section

namespace P20.NS
open P20.Herzog
variable (S : NS) {c k g a b d : Int}

/-! Three singleton externals in the exchange setting (E10 §7.2, Doc 20).
The singleton caps bound every coordinate of every factorization of the packet
level `K` below the critical indices, so by `factorDiff2` the factorization is
unique; it is `(u-1)a+(v-1)b+(w-1)d`, all three residual pair sums divide it and
none can equal a multiple of the third atom.  Hence all three pairs are rigid,
contradicting the exchange pair.  Valid for every residual gcd. -/

theorem threeSum119 {x y z : Int} (w : List Int) (h : ∀ t ∈ w, t=x ∨ t=y ∨ t=z) :
    Mem3 x y z w.sum := by
  induction w with
  | nil => exact ⟨0,0,0,by omega,by omega,by omega,by simp⟩
  | cons t w ih =>
    obtain ⟨i,j,l,hi,hj,hl,e⟩ := ih (fun s hs => h s (by simp [hs]))
    rw [List.sum_cons,e]
    rcases h t (by simp) with q|q|q <;> subst q
    · exact ⟨i+1,j,l,by omega,hj,hl,by rw [Int.add_mul,Int.one_mul]; omega⟩
    · exact ⟨i,j+1,l,hi,by omega,hl,by rw [Int.add_mul (j:Int),Int.one_mul]; omega⟩
    · exact ⟨i,j,l+1,hi,hj,by omega,by rw [Int.add_mul (l:Int),Int.one_mul]; omega⟩

/-- A core-free element is a combination of the residual atoms. -/
theorem residualMem119 (f : S.Frame c k a b d) {v : Int} (hv : S.mem v)
    (nc : ¬ S.Uses v c) (nk : ¬ S.Uses v k) : Mem3 a b d v := by
  obtain ⟨w,hw,e⟩ := S.factor hv
  rw [← e]
  apply threeSum119
  intro z hz
  have az := hw z hz
  have u : S.Uses v z := (S.fullSupport az).mpr ⟨w,⟨hw,e⟩,hz⟩
  rcases f.gen z az with j|j|j|j|j
  · exact .inl j
  · exact (nc (j ▸ u)).elim
  · exact (nk (j ▸ u)).elim
  · exact .inr (.inl j)
  · exact .inr (.inr j)

/-- Uniqueness of capped triples: two factorizations with all coordinates
below the critical indices coincide. -/
theorem cappedUnique {ra rb rd x1 y1 x2 y2 x3 y3 : Int} (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (e1 : ra*a=x1*b+y1*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b)
    {i j l i' j' l' : Int} (hi : 0≤i) (hj : 0≤j) (hl : 0≤l) (hi' : 0≤i') (hj' : 0≤j') (hl' : 0≤l')
    (bi : i<ra) (bj : j<rb) (bl : l<rd) (bi' : i'<ra) (bj' : j'<rb) (bl' : l'<rd)
    (h : i*a+j*b+l*d=i'*a+j'*b+l'*d) : i=i' ∧ j=j' ∧ l=l' := by
  obtain ⟨s1,s2,s3⟩ := herzog ha hb hd ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
  obtain ⟨M,N,A,B,C⟩ := factorDiff2 ha hb hd ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3 h
  -- sign analysis of (M,N)
  have mx : ∀ X : Int, 0<X → (1≤M → X≤M*X) ∧ (M≤-1 → M*X≤-X) := fun X hX =>
    ⟨fun h => by have := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hX); omega,
     fun h => by have := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hX); omega⟩
  have nx : ∀ X : Int, 0<X → (1≤N → X≤N*X) ∧ (N≤-1 → N*X≤-X) := fun X hX =>
    ⟨fun h => by have := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hX); omega,
     fun h => by have := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hX); omega⟩
  have z1 : ∀ X : Int, M=0 → M*X=0 := fun X h => by rw [h,Int.zero_mul]
  have z2 : ∀ X : Int, N=0 → N*X=0 := fun X h => by rw [h,Int.zero_mul]
  have mra := mx ra ca.1; have mx1 := mx x1 p1; have my1 := mx y1 q1
  have nrb := nx rb cb.1; have nx2 := nx x2 p2; have ny2 := nx y2 q2
  have : M=0 ∧ N=0 := by
    rcases Int.lt_trichotomy M 0 with m|m|m <;> rcases Int.lt_trichotomy N 0 with n|n|n
    · have := my1.2 (by omega); have := ny2.2 (by omega); omega
    · have := mra.2 (by omega); have := z2 x2 n; omega
    · have := mra.2 (by omega); have := nx2.1 (by omega)
      have := Int.mul_nonneg (show 0≤N by omega) (show 0≤x2 by omega); omega
    · have := nrb.2 (by omega); have := z1 x1 m; omega
    · exact ⟨m,n⟩
    · have := nrb.1 (by omega); have := z1 x1 m; omega
    · have := mra.1 (by omega)
      have := Int.mul_nonpos_of_nonpos_of_nonneg (show N≤0 by omega) (show 0≤x2 by omega); omega
    · have := mra.1 (by omega); have := z2 x2 n; omega
    · have := my1.1 (by omega); have := ny2.1 (by omega); omega
  obtain ⟨m0,n0⟩ := this
  subst m0 n0
  simp at A B C
  omega

/-- Three singleton externals are impossible in the exchange setting
(nonsymmetric residual Herzog data, every residual gcd). -/
theorem threeSingletons119 (e : S.Ex119 c k g a b d) {ra rb rd x1 y1 x2 y2 x3 y3 : Int}
    (ca : Crit a b d ra) (cb : Crit b a d rb) (cd : Crit d a b rd)
    (p1 : 0<x1) (q1 : 0<y1) (p2 : 0<x2) (q2 : 0<y2) (p3 : 0<x3) (q3 : 0<y3)
    (e1 : ra*a=x1*b+y1*d) (e2 : rb*b=x2*a+y2*d) (e3 : rd*d=x3*a+y3*b)
    {sa sb sd : Int} (ha' : S.ExternalNG g sa) (hb' : S.ExternalNG g sb) (hd' : S.ExternalNG g sd)
    (ga : S.Single (S.F+c-sa) a) (gb : S.Single (S.F+c-sb) b) (gd : S.Single (S.F+c-sd) d) :
    False := by
  have f := e.frame
  have nd := f.nd
  simp at nd
  have ha := f.hi; have hb := f.hj; have hd := f.hk
  have t := e.packet
  have K := S.lastPF.2 _ t.left.1 t.left.2.1
  have kfree := S.core119 t (y:=S.F+c) (by rw [show S.F+c-(S.F+c)=0 by omega]; exact S.zero)
  -- the three pure packets and their caps
  obtain ⟨ma,_,_⟩ := t.packet sa ha'
  obtain ⟨mb,_,_⟩ := t.packet sb hb'
  obtain ⟨md,_,_⟩ := t.packet sd hd'
  obtain ⟨u,u0,ur,eu⟩ := S.singleBelow119 ma ha hb hd (by omega) ga p1 q1 e1
  obtain ⟨v,v0,vr,ev⟩ := S.singleBelow119 mb hb ha hd (by omega) gb p2 q2 e2
  obtain ⟨w,w0,wr,ew⟩ := S.singleBelow119 md hd ha hb (by omega) gd p3 q3 e3
  have nu : ¬ S.mem (S.F+c-u*a) := by rw [show S.F+c-u*a=sa by omega]; exact ha'.1.1.1
  have nv : ¬ S.mem (S.F+c-v*b) := by rw [show S.F+c-v*b=sb by omega]; exact hb'.1.1.1
  have nw : ¬ S.mem (S.F+c-w*d) := by rw [show S.F+c-w*d=sd by omega]; exact hd'.1.1.1
  have yu : S.mem (S.F+c-(u-1)*a) := by
    rw [Int.sub_mul,Int.one_mul,show S.F+c-(u*a-a)=sa+a by omega]; exact ha'.1.1.2 _ ha.1 ha.2.1
  have yv : S.mem (S.F+c-(v-1)*b) := by
    rw [Int.sub_mul,Int.one_mul,show S.F+c-(v*b-b)=sb+b by omega]; exact hb'.1.1.2 _ hb.1 hb.2.1
  have yw : S.mem (S.F+c-(w-1)*d) := by
    rw [Int.sub_mul,Int.one_mul,show S.F+c-(w*d-d)=sd+d by omega]; exact hd'.1.1.2 _ hd.1 hd.2.1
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
  have w2 : 2≤w := by
    apply Classical.byContradiction; intro z
    rcases (show w=0 ∨ w=1 by omega) with h|h <;> subst h
    · simp at ew; have := (t.packet sd hd').2.1; omega
    · exact (t.packet sd hd').2.2 (by rw [ew]; simpa using hd)
  -- every factorization of an element below K is capped
  have capped : ∀ i j l : Int, 0≤i → 0≤j → 0≤l → S.F+c=i*a+j*b+l*d → i<u ∧ j<v ∧ l<w := by
    intro i j l hi hj hl h
    refine ⟨?_,?_,?_⟩
    · apply Classical.byContradiction; intro z; apply nu
      have := S.memOfMem3 ha.1 hb.1 hd.1 ⟨i-u,j,l,by omega,hj,hl,rfl⟩
      exact S.via this (by rw [Int.sub_mul]; omega)
    · apply Classical.byContradiction; intro z; apply nv
      have := S.memOfMem3 ha.1 hb.1 hd.1 ⟨i,j-v,l,hi,by omega,hl,rfl⟩
      exact S.via this (by rw [Int.sub_mul]; omega)
    · apply Classical.byContradiction; intro z; apply nw
      have := S.memOfMem3 ha.1 hb.1 hd.1 ⟨i,j,l-w,hi,hj,by omega,rfl⟩
      exact S.via this (by rw [Int.sub_mul]; omega)
  have uniq : ∀ i j l i' j' l' : Int, 0≤i → 0≤j → 0≤l → 0≤i' → 0≤j' → 0≤l' →
      S.F+c=i*a+j*b+l*d → S.F+c=i'*a+j'*b+l'*d → i=i' ∧ j=j' ∧ l=l' := by
    intro i j l i' j' l' hi hj hl hi' hj' hl' h h'
    have c1 := capped i j l hi hj hl h
    have c2 := capped i' j' l' hi' hj' hl' h'
    exact cappedUnique ha.2.1 hb.2.1 hd.2.1 ca cb cd p1 q1 p2 q2 p3 q3 e1 e2 e3
      hi hj hl hi' hj' hl' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  -- the unique factorization attains all three caps
  have free : ∀ {y : Int}, S.mem (S.F+c-y) → S.mem y → Mem3 a b d (S.F+c-y) := by
    intro y hy sy
    have := S.core119 t (y:=S.F+c-y) (by rw [show S.F+c-(S.F+c-y)=y by omega]; exact sy)
    exact S.residualMem119 f hy this.1 this.2
  obtain ⟨i0,j0,l0,hi0,hj0,hl0,E⟩ := free (y:=0) (by simpa using K) S.zero
  simp at E
  obtain ⟨ia,ja,la,hia,hja,hla,Ea⟩ := free yu (S.intMul119 ha.1 (show 0≤u-1 by omega))
  obtain ⟨ib,jb,lb,hib,hjb,hlb,Eb⟩ := free yv (S.intMul119 hb.1 (show 0≤v-1 by omega))
  obtain ⟨id,jd,ld,hid,hjd,hld,Ed⟩ := free yw (S.intMul119 hd.1 (show 0≤w-1 by omega))
  have h1 := uniq i0 j0 l0 (ia+(u-1)) ja la hi0 hj0 hl0 (by omega) hja hla E
    (by rw [Int.add_mul]; omega)
  have h2 := uniq i0 j0 l0 ib (jb+(v-1)) lb hi0 hj0 hl0 hib (by omega) hlb E
    (by rw [Int.add_mul (jb:Int)]; omega)
  have h3 := uniq i0 j0 l0 id jd (ld+(w-1)) hi0 hj0 hl0 hid hjd (by omega) E
    (by rw [Int.add_mul (ld:Int)]; omega)
  have c0 := capped i0 j0 l0 hi0 hj0 hl0 E
  have ei : i0=u-1 := by omega
  have ej : j0=v-1 := by omega
  have el : l0=w-1 := by omega
  -- each residual pair sum divides K and is not a multiple of the third atom
  have div : ∀ {y : Int}, Mem3 a b d (S.F+c-y) → S.mem (S.F+c-y) := fun h =>
    S.memOfMem3 ha.1 hb.1 hd.1 h
  have mulNe : ∀ (x y z : Int) (n : Nat) (X Y Z : Int), 1≤X → 1≤Y → 0≤Z →
      S.F+c=X*x+Y*y+Z*z → x+y=(n:Int)*z → S.F+c=(X-1)*x+(Y-1)*y+(Z+n)*z := by
    intro x y z n X Y Z _ _ _ h e
    rw [Int.sub_mul,Int.sub_mul,Int.add_mul,Int.one_mul,Int.one_mul]; omega
  have rab : S.RigidNG a b := by
    have dv : S.mem (S.F+c-(a+b)) := div ⟨u-2,v-2,w-1,by omega,by omega,by omega,by
      rw [Int.sub_mul,Int.sub_mul,Int.sub_mul]; rw [ei,ej,el,Int.sub_mul,Int.sub_mul,Int.sub_mul] at E; omega⟩
    obtain ⟨nc,nk⟩ := S.core119 t dv
    apply S.pairRigid119 ha hb hd (c:=c) (k:=k) (fun z hz => by have := f.gen z hz; omega)
      (by omega) (by omega) (by omega) nc nk
    intro n en
    have := mulNe a b d n i0 j0 l0 (by omega) (by omega) (by omega) E en
    have := uniq i0 j0 l0 (i0-1) (j0-1) (l0+n) hi0 hj0 hl0 (by omega) (by omega) (by omega) E this
    omega
  have rad : S.RigidNG a d := by
    have dv : S.mem (S.F+c-(a+d)) := div ⟨u-2,v-1,w-2,by omega,by omega,by omega,by
      rw [Int.sub_mul,Int.sub_mul,Int.sub_mul]; rw [ei,ej,el,Int.sub_mul,Int.sub_mul,Int.sub_mul] at E; omega⟩
    obtain ⟨nc,nk⟩ := S.core119 t dv
    apply S.pairRigid119 ha hd hb (c:=c) (k:=k) (fun z hz => by have := f.gen z hz; omega)
      (by omega) (by omega) (by omega) nc nk
    intro n en
    have E' : S.F+c=i0*a+l0*d+j0*b := by omega
    have := mulNe a d b n i0 l0 j0 (by omega) (by omega) (by omega) E' en
    have := uniq i0 j0 l0 (i0-1) (j0+n) (l0-1) hi0 hj0 hl0 (by omega) (by omega) (by omega) E (by omega)
    omega
  have rbd : S.RigidNG b d := by
    have dv : S.mem (S.F+c-(b+d)) := div ⟨u-1,v-2,w-2,by omega,by omega,by omega,by
      rw [Int.sub_mul,Int.sub_mul,Int.sub_mul]; rw [ei,ej,el,Int.sub_mul,Int.sub_mul,Int.sub_mul] at E; omega⟩
    obtain ⟨nc,nk⟩ := S.core119 t dv
    apply S.pairRigid119 hb hd ha (c:=c) (k:=k) (fun z hz => by have := f.gen z hz; omega)
      (by omega) (by omega) (by omega) nc nk
    intro n en
    have E' : S.F+c=j0*b+l0*d+i0*a := by omega
    have := mulNe b d a n j0 l0 i0 (by omega) (by omega) (by omega) E' en
    have := uniq i0 j0 l0 (i0+n) (j0-1) (l0-1) hi0 hj0 hl0 (by omega) (by omega) (by omega) E (by omega)
    omega
  exact S.exchangeRigid119 e rab rad rbd
end P20.NS
