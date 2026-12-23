module

public import P20.Midpoint.Tables

@[expose] public section

namespace P20.NS
variable (S : NS)
set_option maxHeartbeats 1200000

structure Vec where
  a : Int
  x : Int
  i : Int
  j : Int
  k : Int

def Vec.plus (v w : Vec) : Vec := ⟨v.a+w.a,v.x+w.x,v.i+w.i,v.j+w.j,v.k+w.k⟩
def Vec.minus (v w : Vec) : Vec := ⟨v.a-w.a,v.x-w.x,v.i-w.i,v.j-w.j,v.k-w.k⟩
def dot (a x i j k : Int) (v : Vec) := v.a*a+v.x*x+v.i*i+v.j*j+v.k*k
def Vec.Neg (v : Vec) := v.a<0 ∨ v.x<0 ∨ v.i<0 ∨ v.j<0 ∨ v.k<0

variable {a x i j k : Int}
theorem dotPlus (v w : Vec) : dot a x i j k (v.plus w) =
    dot a x i j k v + dot a x i j k w := by
  simp only [dot,Vec.plus,Int.add_mul]; omega

theorem dotMinus (v w : Vec) : dot a x i j k (v.minus w) =
    dot a x i j k v - dot a x i j k w := by
  simp only [dot,Vec.minus,Int.sub_mul]; omega

theorem scaleMem {z : Int} (h : S.mem z) {n : Int} (p : 0≤n) : S.mem (n*z) := by
  have e := S.mult_mem h n.toNat
  rwa [multValue,Int.toNat_of_nonneg p] at e

theorem negative (g : S.Frame a x i j k) {d : Int} (h : ¬ S.mem d)
    (v : Vec) (e : dot a x i j k v=d) : v.Neg := by
  unfold Vec.Neg
  apply Classical.byContradiction
  intro ne
  apply h
  rw [← e]
  exact S.add (S.add (S.add (S.add (S.scaleMem g.ha.1 (by omega))
    (S.scaleMem g.hx.1 (by omega))) (S.scaleMem g.hi.1 (by omega)))
    (S.scaleMem g.hj.1 (by omega))) (S.scaleMem g.hk.1 (by omega))

theorem negative3 (g : S.Frame a x i j k) {u v w z : Vec} {p q r t d : Int}
    (hu : dot a x i j k u=p) (hv : dot a x i j k v=q) (hw : dot a x i j k w=r)
    (hz : dot a x i j k z=t) (e : q+r-p+t=d) (h : ¬S.mem d) :
    (((v.plus w).minus u).plus z).Neg := by
  apply S.negative g h
  rw [dotPlus,dotMinus,dotPlus,hv,hw,hu,hz,e]

def word5 (a x i j k : Int) (A X I J K : Nat) :=
  mult a A + mult x X + mult i I + mult j J + mult k K

theorem factor5 (g : S.Frame a x i j k) {v : Int} (h : S.mem v) :
    ∃ A X I J K, v=word5 a x i j k A X I J K := by
  obtain ⟨w,hw,e⟩ := S.factor h
  subst v
  clear h
  induction w with
  | nil => exact ⟨0,0,0,0,0,rfl⟩
  | cons z w ih =>
    obtain ⟨A,X,I,J,K,ew⟩ := ih (fun y hy => hw y (by simp [hy]))
    rw [List.sum_cons,ew]
    rcases g.gen z (hw z (by simp)) with rfl|rfl|rfl|rfl|rfl
    · exact ⟨A,X,I+1,J,K,by simp only [word5,nextMult]; omega⟩
    · exact ⟨A+1,X,I,J,K,by simp only [word5,nextMult]; omega⟩
    · exact ⟨A,X+1,I,J,K,by simp only [word5,nextMult]; omega⟩
    · exact ⟨A,X,I,J+1,K,by simp only [word5,nextMult]; omega⟩
    · exact ⟨A,X,I,J,K+1,by simp only [word5,nextMult]; omega⟩

theorem wordUses (g : S.Frame a x i j k) {v : Int} {A X I J K : Nat}
    (e : v=word5 a x i j k A X I J K) :
    (0<A → S.Uses v a) ∧ (0<X → S.Uses v x) ∧ (0<I → S.Uses v i) ∧
    (0<J → S.Uses v j) ∧ (0<K → S.Uses v k) := by
  unfold word5 at e
  have ha := S.mult_mem g.ha.1 A
  have hx := S.mult_mem g.hx.1 X
  have hi := S.mult_mem g.hi.1 I
  have hj := S.mult_mem g.hj.1 J
  have hk := S.mult_mem g.hk.1 K
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact fun p => S.usesMore (S.usesPow g.ha p)
      (S.via (S.add (S.add (S.add hx hi) hj) hk) (by omega))
  · exact fun p => S.usesMore (S.usesPow g.hx p)
      (S.via (S.add (S.add (S.add ha hi) hj) hk) (by omega))
  · exact fun p => S.usesMore (S.usesPow g.hi p)
      (S.via (S.add (S.add (S.add ha hx) hj) hk) (by omega))
  · exact fun p => S.usesMore (S.usesPow g.hj p)
      (S.via (S.add (S.add (S.add ha hx) hi) hk) (by omega))
  · exact fun p => S.usesMore (S.usesPow g.hk p)
      (S.via (S.add (S.add (S.add ha hx) hi) hj) (by omega))

theorem noCoeff {n : Nat} {v z : Int}
    (h : 0<n → S.Uses v z) (k : ¬ S.Uses v z) : n=0 :=
  Nat.eq_zero_of_not_pos (fun l => k (h l))
theorem binaryWord {v y z : Int} (hv : S.mem v)
    (allowed : ∀ b, S.Atom b → S.Uses v b → b=y ∨ b=z) :
    ∃ Y Z, v=mult y Y + mult z Z := by
  obtain ⟨w,h,e⟩ := S.factor hv
  have outer : ∀ b ∈ w, b=y ∨ b=z := by
    intro b hb
    have ha := h b hb
    exact allowed b ha ((S.fullSupport ha).mpr ⟨_,⟨h,e⟩,hb⟩)
  subst v
  clear hv h allowed
  induction w with
  | nil => exact ⟨0,0,rfl⟩
  | cons b w ih =>
    obtain ⟨Y,Z,eq⟩ := ih (fun t ht => outer t (by simp [ht]))
    rw [List.sum_cons,eq]
    rcases outer b (by simp) with rfl|rfl
    · exact ⟨Y+1,Z,by rw [nextMult]; omega⟩
    · exact ⟨Y,Z+1,by rw [nextMult]; omega⟩

theorem belowSupport {v w b : Int} (h : S.mem (v-w)) (t : S.Support v [a,x])
    (hb : S.Atom b) (u : S.Uses w b) : b=a ∨ b=x := by
  simpa using (t b hb).mp (S.usesMore u h)

def Together (v y z : Int) := S.mem (v-y-z)

theorem mixedWord {v y z : Int} (hy : S.Atom y) (hz : S.Atom z)
    (t : S.Support v [y,z]) :
    S.Together v y z ↔ ∃ Y Z, v=mult y Y+mult z Z ∧ 0<Y ∧ 0<Z := by
  constructor
  · intro h
    have mem : S.mem (v-(v-y-z)) := S.via (S.add hy.1 hz.1) (by omega)
    obtain ⟨Y,Z,eq⟩ := S.binaryWord h (fun _ => S.belowSupport mem t)
    exact ⟨Y+1,Z+1,by rw [nextMult,nextMult]; omega,by omega,by omega⟩
  · rintro ⟨Y,Z,e,l,r⟩
    have u : S.mem (mult y Y-y) := S.usesPow hy l
    have w : S.mem (mult z Z-z) := S.usesPow hz r
    exact S.via (S.add u w) (by omega : _=v-y-z)

theorem belowSingle {v w y : Int} (h : S.mem (v-w)) (t : S.Single v y) :
    S.Single w y := fun z hz u => t z hz (S.usesMore u h)

theorem separateStep {v y z : Int} (hy : S.Atom y) (hz : S.Atom z) (d : y≠z)
    (t : S.Support v [y,z]) (sep : ¬S.Together v y z) :
    ∃ n, S.Critical y (n+1) ∧ v=mult y (n+1) := by
  have h := (t y hy).mpr (by simp)
  have k := (t z hz).mpr (by simp)
  have l : S.Single (v-y) y := by
    intro b hb u
    have e := S.belowSupport (S.via hy.1 (by omega : y=v-(v-y))) t hb u
    exact e.resolve_right (fun r => sep (r ▸ u : S.Uses (v-y) z))
  obtain ⟨m,em⟩ := S.onlyMult h l
  obtain ⟨c,hc⟩ := S.criticalExists hy hz (Ne.symm d)
  have ev : v=mult y (m+1) := by rw [nextMult]; omega
  have upper : c≤m+1 := by
    apply Nat.le_of_not_lt
    intro b
    exact d (S.shortSingle hc b z hz (ev ▸ k)).symm
  have lower : m<c := by
    apply Nat.lt_of_not_ge
    intro b
    obtain ⟨w,hw,n⟩ := hc.1.2
    have lp := S.belowSingle (S.via (S.diffMult hy.1 b) (by omega : _=v-y-mult y c)) l
    have ne : w≠[] := by
      intro r
      have pos := posMult hy.2.1 hc.1.1
      have eq := hw.2
      rw [r,List.sum_nil] at eq
      omega
    match w with
    | z'::w =>
      have az := hw.1 z' (by simp)
      have u := (S.fullSupport az).mpr ⟨_,hw,by simp⟩
      exact n (lp z' az u ▸ (show z' ∈ z'::w by simp))
  exact ⟨m,(show c=m+1 by omega) ▸ hc,ev⟩

theorem swapSupport {v y z : Int} (h : S.Support v [y,z]) : S.Support v [z,y] := by
  intro b hb
  rw [h b hb]
  simp [or_comm]

theorem splitForces {v y z p h : Int} {n : Nat}
    (hy : S.Atom y) (c : S.Critical y (n+1)) (e : v=mult y (n+1))
    (t : S.Support v [y,z]) (entry : S.Entry p h y) : h=z := by
  obtain ⟨hp,hh,m,c',eq⟩ := (S.entryIff hy).mp entry
  have d := S.criticalUnique c c'
  rw [d,nextMult] at e
  have u : S.Uses v h := S.via (hp.1.2 y hy.1 hy.2.1) (by omega : _=v-h)
  have mem := (t h hh).mp u
  simp at mem
  have t1 := S.atSingle hp.1 hh entry.2.2
  exact mem.resolve_left (fun a => S.noLoop hp.1 h (by subst y; exact t1))

theorem splitPair {f v y z : Int}
    (u : S.Isolated f a x) (hy : S.Atom y) (hz : S.Atom z) (d : y≠z)
    (t : S.Support v [y,z]) (sep : ¬S.Together v y z) :
    (∀ p h, S.Entry p h y → h=z) ∧ (∀ p h, S.Entry p h z → h=y) ∧
    ∃ p, S.Entry p z y ∧ S.Entry p y z := by
  obtain ⟨n,c,e⟩ := S.separateStep hy hz d t sep
  have w := S.swapSupport t
  have no : ¬S.Together v z y := fun b => sep (S.via b (by omega : v-z-y=v-y-z))
  obtain ⟨m,c',e'⟩ := S.separateStep hz hy d.symm w no
  have left := fun p h => S.splitForces (p:=p) (h:=h) hy c e t
  have right := fun p h => S.splitForces (p:=p) (h:=h) hz c' e' w
  refine ⟨left,right,?_⟩
  obtain ⟨p,b,ep⟩ := u.full y hy
  obtain ⟨q,l,eq⟩ := u.full z hz
  have eb := left p b ep
  have el := right q l eq
  subst b l
  obtain ⟨_,_,B,cb,eb⟩ := (S.entryIff hy).mp ep
  obtain ⟨_,_,L,cl,el⟩ := (S.entryIff hz).mp eq
  rw [S.criticalUnique c cb,nextMult] at e
  rw [S.criticalUnique c' cl,nextMult] at e'
  exact ⟨p,ep,(show q=p by omega) ▸ eq⟩
theorem splitNoX {f h y} (u : S.Isolated f a x) (hh : S.Atom h) (hy : S.Atom y)
    (d : y≠x) (t : S.Support (f+h) [y,x]) : S.Together (f+h) y x := by
  apply Classical.byContradiction
  intro no
  obtain ⟨_,w,_⟩ := S.splitPair u hy u.hx d t no
  have e := w f a ⟨u.hf,u.ha,u.fa⟩
  subst y
  have t' := S.swapSupport t
  have sep : ¬S.Together (f+h) x a :=
    fun b => no (S.via b (by omega : f+h-x-a=f+h-a-x))
  obtain ⟨m,c,em⟩ := S.separateStep u.hx u.ha (Ne.symm d) t' sep
  obtain ⟨n,b,en⟩ := (S.singleReturn u.hf.1 u.ha u.hx).mp u.fa
  rw [S.criticalUnique c b,nextMult] at em
  have r := hh.2.2 a x u.ha.1 u.hx.1 (by omega)
  have hap := u.ha.2.1
  have hxp := u.hx.2.1
  omega

theorem fork {f : Int} (u : S.Isolated f a x) (g : S.Frame a x i j k)
    (t : S.Support (f+k) [a,x,i]) (no : ¬ S.Together (f+k) a x) :
    (∃ A N, f+k=mult a A+mult i N ∧ 0<A) ∧
    ∃ X I, f+k=mult x X+mult i I ∧ 0<X ∧ 0<I := by
  have wa := (t a g.ha).mpr (by simp)
  have wx := (t x g.hx).mpr (by simp)
  have p : ∀ b, S.Atom b → S.Uses (f+k-a) b → b=a ∨ b=i := by
    intro b hb ub
    have hx := (t b hb).mp (S.usesMore ub (S.via g.ha.1 (by omega)))
    simp at hx
    exact hx.imp_right (fun q => q.resolve_left (fun r => no (r ▸ ub : S.Uses (f+k-a) x)))
  have q : ∀ b, S.Atom b → S.Uses (f+k-x) b → b=x ∨ b=i := by
    intro b hb ub
    have hx := (t b hb).mp (S.usesMore ub (S.via g.hx.1 (by omega)))
    simp at hx
    exact hx.resolve_left (fun r => no (S.via ub (by omega : f+k-x-b=f+k-a-x)))
  obtain ⟨A,N,en⟩ := S.binaryWord wa p
  obtain ⟨X,I,ei⟩ := S.binaryWord wx q
  refine ⟨⟨A+1,N,by rw [nextMult]; omega,by omega⟩,X+1,I,by rw [nextMult]; omega,by omega,?_⟩
  obtain ⟨m,c,em⟩ := (S.singleReturn u.hf.1 g.ha g.hx).mp u.fa
  have nd := g.nd
  simp at nd
  have l := S.proper g.hk g.ha (Ne.symm nd.1.2.2.2) g.hx.1 em
    (S.via (S.mult_mem g.hi.1 I) (by rw [nextMult]; omega : _=f+k-mult x (X+1)))
  apply Nat.pos_of_ne_zero
  intro r
  rw [r,zeroMult] at ei
  have h := S.shortSingle c (show X+1<m+1 by omega)
  have d : f+k=mult x (X+1) := by rw [nextMult]; omega
  exact nd.1.1 (h a g.ha (d ▸ wa))

end P20.NS
