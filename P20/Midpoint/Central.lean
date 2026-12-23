module

public import P20.Basic

@[expose] public section

namespace P20.NS
set_option maxHeartbeats 1600000
variable (S : NS)

theorem via {u v : Int} (h : S.mem u) (e : u=v) : S.mem v := e ▸ h

@[simp] theorem zeroMult (z : Int) : mult z 0 = 0 := rfl
@[simp] theorem nextMult (z : Int) (n : Nat) : mult z (n+1) = mult z n + z := rfl

theorem predMult (z : Int) {n : Nat} (p : 0<n) :
    mult z (n-1) + z = mult z n := by
  rw [← nextMult, Nat.sub_add_cancel p]

theorem twiceMult (z : Int) (n : Nat) : mult z (2*n) = mult z n + mult z n := by
  rw [Nat.two_mul, mult_split]

theorem strictMult {z : Int} {m n : Nat} (p : 0<z) (l : m<n) :
    mult z m < mult z n := by
  have e := mult_split z m (n-m)
  rw [show m+(n-m)=n by omega] at e
  have h : 0 + ((n-m : Nat) : Int) ≤ mult z (n-m) := grows 0 z p _
  omega

theorem posMult {z : Int} {n : Nat} (p : 0<z) (l : 0<n) : 0 < mult z n :=
  strictMult p l

theorem usesDiff {z : Int} {m n : Nat} (a : S.Atom z) (l : m<n) :
    S.Uses (mult z n - mult z m) z := by
  unfold Uses
  have h := S.diffMult a.1 (show m+1 ≤ n by omega)
  rw [nextMult] at h
  exact S.via h (by omega)

theorem usesPow {z : Int} {n : Nat} (a : S.Atom z) (l : 0<n) :
    S.Uses (mult z n) z := by
  simpa using S.usesDiff a l

theorem usesMore {u v z : Int} (a : S.Uses u z) (h : S.mem (v-u)) :
    S.Uses v z := by
  unfold Uses at *
  exact S.via (S.add a h) (by omega)

theorem halves {a j f r s i : Int} {B J : Nat}
    (ha : S.Atom a) (hj : S.Atom j) (d : a≠j)
    (hr : S.PF r) (hs : S.PF s)
    (mid : f+f=r+s)
    (sa : S.Single (s+i) a) (rj : S.Single (r+i) j) (hi : S.Atom i)
    (ef : f+i=mult a B+mult j J) :
    s+i=mult a (2*B) ∧ r+i=mult j (2*J) := by
  obtain ⟨u,eu⟩ := S.onlyMult (hs.2 i hi.1 hi.2.1) sa
  obtain ⟨v,ev⟩ := S.onlyMult (hr.2 i hi.1 hi.2.1) rj
  have ca := twiceMult a B
  have cj := twiceMult j J
  have l : 2*B ≤ u := by
    apply Nat.le_of_not_lt
    intro h
    have t := S.usesDiff ha h
    exact d (rj a ha (S.usesMore t (S.via (S.mult_mem hj.1 (2*J)) (by omega))))
  have t : 2*J ≤ v := by
    apply Nat.le_of_not_lt
    intro h
    have w := S.usesDiff hj h
    exact d (sa j hj (S.usesMore w (S.via (S.mult_mem ha.1 (2*B)) (by omega)))).symm
  have am := S.pos (S.diffMult ha.1 l)
  have jm := S.pos (S.diffMult hj.1 t)
  omega
theorem threeMix {a x i f k s : Int} {m B X I A N : Nat}
    (ha : S.Atom a) (hx : S.Atom x) (hi : S.Atom i) (hk : S.Atom k)
    (ax : a≠x) (ka : k≠a) (cx : S.Critical x (m+1)) (sa : S.Single (s+i) a)
    (ea : f+a=mult x m) (es : s+i=mult a (2*B))
    (hA : 0<A) (hX : 0<X) (eka : f+k=mult a A+mult i N)
    (ekx : f+k=mult x X+mult i I) : X<m ∧ N<I ∧ 2*B<A := by
  have xm := S.proper hk ha ka hx.1 ea (S.via (S.mult_mem hi.1 I) (by omega : _=f+k-mult x X))
  have ni : N<I := by
    apply Nat.lt_of_not_ge
    intro l
    have u := S.shortSingle cx (show X<m+1 by omega)
    exact ax (u a ha (S.usesMore (S.usesPow ha hA) (S.via (S.diffMult hi.1 l) (by omega))))
  have ba : 2*B<A := by
    apply Nat.lt_of_not_ge
    intro l
    have h := S.add (S.diffMult hi.1 (Nat.le_of_lt ni)) (S.diffMult ha.1 l)
    exact ax (sa x hx (S.usesMore (S.usesPow hx hX) (S.via h (by omega)))).symm
  exact ⟨xm,ni,ba⟩

theorem lockJ {a i j k f r : Int} {B J H Q A N d : Nat}
    (ha : S.Atom a) (hj : S.Atom j) (hi : S.Atom i) (hk : S.Atom k)
    (aj : a≠j) (ij : i≠j) (kj : k≠j)
    (hf : S.PF f) (rj : S.Single (r+i) j)
    (ej : r+i=mult j (2*J)) (ei : f+i=mult a B+mult j J)
    (ed : r+a=mult k d) (eh : f+j=mult a H+mult k Q)
    (ek : f+k=mult a A+mult i N) (ba : 2*B<A) (pj : 0<J) :
    mult j J=j ∧ B=H+1 ∧ d=Q := by
  have tj := twiceMult j J
  have qd : Q≤d := by
    apply Nat.le_of_not_lt
    intro l
    have u := S.diffMult hk.1 (show d+1≤Q by omega)
    rw [nextMult] at u
    have v := S.diffMult ha.1 (show B≤A by omega)
    have w := S.usesPow hj pj
    unfold Uses at w
    exact hf.1 (S.via (S.add (S.add u (S.mult_mem ha.1 H))
      (S.add ha.1 (S.add v (S.add w (S.mult_mem hi.1 N))))) (by omega))
  have hb : H<B := by
    apply Nat.lt_of_not_ge
    intro l
    have t := S.diffMult hj.1 (show J+1≤2*J by omega)
    rw [nextMult] at t
    exact ij (rj i hi (S.via (S.add t (S.add (S.diffMult ha.1 l)
      (S.mult_mem hk.1 Q))) (by omega : _=r+i-i)))
  have u := S.diffMult ha.1 hb
  rw [nextMult] at u
  have v := S.diffMult hk.1 qd
  have h : B=H+1 := by
    apply Classical.byContradiction
    intro h
    have t := S.usesDiff ha (show H+1<B by omega)
    unfold Uses at t
    rw [nextMult] at t
    exact aj (rj a ha (S.via (S.add (S.add t v) (S.add (S.mult_mem hj.1 J) hj.1))
      (by omega : _=r+i-a)))
  have g : d=Q := by
    apply Classical.byContradiction
    intro g
    have t := S.usesDiff hk (show Q<d by omega)
    unfold Uses at t
    exact kj (rj k hk (S.via (S.add (S.add u t) (S.add (S.mult_mem hj.1 J) hj.1))
      (by omega : _=r+i-k)))
  rw [h,nextMult] at ei
  rw [g] at ed
  exact ⟨by omega,h,g⟩
theorem twoJ {a x i j k f s : Int} {L M B : Nat}
    (ha : S.Atom a) (hx : S.Atom x) (hi : S.Atom i) (hj : S.Atom j) (hk : S.Atom k)
    (xi : x≠i) (hs : S.PF s) (sk : S.Single (s+k) i)
    (no : ¬S.Uses (f+x) k) (ei : f+i=mult a B+j)
    (ex : f+x=mult i L+mult j M) (pm : 0<M) : 2≤M := by
  obtain ⟨b,e⟩ := S.onlyMult (hs.2 k hk.1 hk.2.1) sk
  have lb : L<b := by
    apply Nat.lt_of_not_ge
    intro l
    have v := S.mult_mem hj.1 M
    have t := hs.2 _ v (posMult hj.2.1 pm)
    exact no (S.via (S.add t (S.diffMult hi.1 l)) (by omega : _=f+x-k))
  apply Nat.le_of_not_lt
  intro l
  rw [show M=0+1 by omega,nextMult,zeroMult] at ex
  have t := S.diffMult hi.1 lb
  rw [nextMult] at t
  exact xi (sk x hx (S.via (S.add t (S.mult_mem ha.1 B)) (by omega : _=s+k-x)))

theorem fourCover {a x i j k f r s : Int} {m B L M A N d : Nat}
    (ha : S.Atom a) (hx : S.Atom x) (hi : S.Atom i) (hj : S.Atom j) (hk : S.Atom k)
    (gen : ∀ g, S.Atom g → g=i ∨ g=a ∨ g=x ∨ g=j ∨ g=k)
    (hr : S.PF r) (hf : S.PF f) (hs : S.PF s)
    (mid : f+f=S.F) (pair : r+s=S.F)
    (er : r+i=j+j) (ef : f+i=mult a B+j) (es : s+i=mult a (2*B))
    (ed : r+a=mult k d) (ea : f+a=mult x m)
    (ex : f+x=mult i L+mult j M) (ek : f+k=mult a A+mult i N)
    (pb : 0<B) (pl : 0<L) (pm : 2≤M) (ba : 2*B<A) : S.Bound 4 := by
  have tb := twiceMult a B
  have bp := predMult a pb
  have dp := predMult a (show 0<2*B by omega)
  have v : S.mem (mult i L-i) := S.usesPow hi pl
  have bb := S.diffMult ha.1 (show 2*B≤A by omega)
  have ab := S.diffMult ha.1 (show B≤A by omega)
  have mn := S.mult_mem hi.1 N
  have lm := S.mult_mem hi.1 L
  have j1 := S.diffMult hj.1 (show 0+1≤M by omega)
  have j2 := S.diffMult hj.1 (show 0+1+1≤M by omega)
  simp only [nextMult,zeroMult] at j1 j2
  apply S.boxes (B:=B) (m:=m) (d:=d) hi.1 hi.2.1 ha.1 hx.1 hj.1 hk.1 gen hr hf hs
  · simpa [val4, show mult j 2=0+j+j from rfl] using er
  · simpa [val4, show mult j 1=0+j from rfl] using ef
  · simpa [val4] using es
  · simp only [val4,zeroMult]
    omega
  · simp only [val4,zeroMult, show (mult j 1)=0+j from rfl]
    omega
  intro U V W Y h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with e|e|e|e|e|e|e <;> cases e <;>
    simp only [Uses,val4,show mult a (2*B+1)=mult a (2*B)+a from rfl,
      show mult x (m+1)=mult x m+x from rfl, show mult k (d+1)=mult k d+k from rfl,
      zeroMult,show mult x 1=0+x from rfl,show mult j 1=0+j from rfl,show mult k 1=0+k from rfl]
  · exact S.via (hs.2 a ha.1 ha.2.1) (by omega)
  · exact S.via (S.add ha.1 (S.add v (S.mult_mem hj.1 M))) (by omega)
  · exact S.via (S.add (hf.2 a ha.1 ha.2.1) (S.add bb mn)) (by omega)
  · exact S.via (hs.2 k hk.1 hk.2.1) (by omega)
  · exact S.via (S.add lm j1) (by omega)
  · exact S.via (S.add ab mn) (by omega)
  · exact S.via (S.add bb (S.add lm (S.add mn (S.add hi.1 j2)))) (by omega)
structure Frame (a x i j k : Int) : Prop where
  ha : S.Atom a
  hx : S.Atom x
  hi : S.Atom i
  hj : S.Atom j
  hk : S.Atom k
  gen : ∀ g, S.Atom g → g=i ∨ g=a ∨ g=x ∨ g=j ∨ g=k
  nd : [a,x,i,j,k].Nodup

def ExactPF4 (r f s : Int) := S.Bound 4 ∧ [r,f,s,S.F].Nodup ∧
  ∀ p, S.PF p ↔ p=r ∨ p=f ∨ p=s ∨ p=S.F

theorem exactPF {f r s} (hr : S.P r) (hf : S.P f) (hs : S.P s)
    (mid : f+f=S.F) (pair : r+s=S.F) (df : r≠f) (bound : S.Bound 4) :
    S.ExactPF4 r f s := by
  have er := hr.2
  have ef := hf.2
  have es := hs.2
  have nd : [r,f,s,S.F].Nodup := by simp; omega
  refine ⟨bound, nd, ?_⟩
  intro p
  constructor
  · intro hp
    apply Classical.byContradiction
    intro hn
    have np : [p,r,f,s,S.F].Nodup := List.nodup_cons.mpr ⟨by simpa using hn,nd⟩
    have h := bound _ np (by
      intro u hu
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl|rfl|rfl|rfl
      exact hp
      exact hr.1
      exact hf.1
      exact hs.1
      exact S.lastPF)
    exact Nat.not_succ_le_self 4 h
  · rintro (rfl|rfl|rfl|rfl)
    exact hr.1
    exact hf.1
    exact hs.1
    exact S.lastPF

/-- Analytic conclusion of 3C. No critical index has a prescribed numerical bound. -/
theorem center {a x i j k f r s : Int} {m B J H Q A N X I L M : Nat}
    (g : S.Frame a x i j k) (hr : S.P r) (hf : S.P f) (hs : S.P s)
    (mid : f+f=S.F) (pair : r+s=S.F) (df : r≠f)
    (rk : S.Single (r+a) k) (si : S.Single (s+k) i)
    (rj : S.Single (r+i) j) (sa : S.Single (s+i) a)
    (cx : S.Critical x (m+1)) (ea : f+a=mult x m)
    (ex : f+x=mult i L+mult j M) (ei : f+i=mult a B+mult j J)
    (eh : f+j=mult a H+mult k Q) (eka : f+k=mult a A+mult i N)
    (ekx : f+k=mult x X+mult i I) (no : ¬ S.Uses (f+x) k)
    (pb : 0<B) (pj : 0<J) (pl : 0<L) (pm : 0<M)
    (pa : 0<A) (px : 0<X) : S.ExactPF4 r f s := by
  have nd := g.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  rcases nd with ⟨⟨ax,_,aj,ak⟩,⟨xi,_,_⟩,⟨ij,_⟩,jk,_⟩
  obtain ⟨es,er⟩ := S.halves g.ha g.hj aj hr.1 hs.1 (mid.trans pair.symm) sa rj g.hi ei
  obtain ⟨_,_,ba⟩ := S.threeMix g.ha g.hx g.hi g.hk ax (Ne.symm ak)
    cx sa ea es pa px eka ekx
  obtain ⟨d,ed⟩ := S.onlyMult (hr.1.2 a g.ha.1 g.ha.2.1) rk
  obtain ⟨bj,_,_⟩ := S.lockJ g.ha g.hj g.hi g.hk aj ij (Ne.symm jk)
    hf.1 rj er ei ed eh eka ba pj
  rw [twiceMult,bj] at er
  rw [bj] at ei
  have mm := S.twoJ g.ha g.hx g.hi g.hj g.hk xi hs.1 si no ei ex pm
  exact S.exactPF hr hf hs mid pair df
    (S.fourCover g.ha g.hx g.hi g.hj g.hk g.gen hr.1 hf.1 hs.1 mid pair er ei es
      ed ea ex eka pb pl mm ba)

end P20.NS
