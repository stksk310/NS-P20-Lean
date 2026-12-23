module

public import P20.Midpoint.Central

@[expose] public section

namespace P20.NS
variable (S : NS)

def Entry (p h z : Int) := S.P p ∧ S.Atom h ∧ S.Single (p+h) z

theorem entryIff {p h z : Int} (hz : S.Atom z) : S.Entry p h z ↔
    S.P p ∧ S.Atom h ∧ ∃ n, S.Critical z (n+1) ∧ p+h=mult z n := by
  unfold Entry
  constructor
  · rintro ⟨hp,hh,t⟩
    exact ⟨hp,hh,(S.singleReturn hp.1 hh hz).mp t⟩
  · rintro ⟨hp,hh,t⟩
    exact ⟨hp,hh,(S.singleReturn hp.1 hh hz).mpr t⟩

structure Isolated (f a x : Int) : Prop where
  five : S.Five
  asy : S.AS
  hf : S.P f
  mid : f+f=S.F
  ha : S.Atom a
  hx : S.Atom x
  fa : S.Single (f+a) x
  lone : ∀ z, S.Atom z → ∀ h, S.Entry f h z → z=x
  unique : ∀ p h, S.Entry p h x → h=a
  full : ∀ z, S.Atom z → ∃ p h, S.Entry p h z

theorem anyUse {v} (h : S.mem v) (p : 0<v) : ∃ z, S.Atom z ∧ S.Uses v z := by
  obtain ⟨w,hw⟩ := S.factor h
  cases w with
  | nil => have : (0:Int)=v := hw.2; omega
  | cons z w =>
    have hz := hw.1 z (by simp)
    exact ⟨z,hz,(S.fullSupport hz).mpr ⟨_,hw,by simp⟩⟩

theorem atSingle {p h z} (hp : S.PF p) (hh : S.Atom h) (u : S.Single (p+h) z) :
    S.Uses (p+h) z := by
  have := hh.2.1
  have := S.pfPositive hp
  obtain ⟨y,hy,t⟩ := S.anyUse (hp.2 h hh.1 hh.2.1) (by have := hh.2.1; omega)
  exact u _ hy t ▸ t

theorem noLoop {p} (hp : S.PF p) (h : Int) : ¬ S.Uses (p+h) h := by
  simpa [Uses] using hp.1

theorem frameExists {a x} (five : S.Five) (ha : S.Atom a) (hx : S.Atom x) (ax : a≠x) :
    ∃ i j k, S.Frame a x i j k := by
  obtain ⟨l,d,n,e⟩ := five
  have m := List.perm_cons_erase ((e a).mpr ha)
  have t := (List.mem_erase_of_ne (Ne.symm ax)).mpr ((e x).mpr hx)
  have w := m.trans ((List.perm_cons_erase t).cons a)
  obtain ⟨u,perm⟩ : ∃ u, l.Perm (a::x::u) := ⟨_,w⟩
  have len : u.length=3 := by have := perm.length_eq; simp at this; omega
  match u with
  | [i,j,k] =>
    have atoms : ∀ g, g ∈ [a,x,i,j,k] ↔ S.Atom g := fun g => perm.mem_iff.symm.trans (e g)
    refine ⟨i,j,k,ha,hx,(atoms i).mp (by simp),(atoms j).mp (by simp),
      (atoms k).mp (by simp),?_,perm.nodup_iff.mp d⟩
    intro g hg
    have h := (atoms g).mpr hg
    simp at h
    rcases h with h|h|h|h|h <;> simp [h]
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len

theorem swapIJ {a x i j k} (g : S.Frame a x i j k) : S.Frame a x j i k := by
  refine ⟨g.ha,g.hx,g.hj,g.hi,g.hk,?_,
    (((List.Perm.swap j i [k]).cons x).cons a).nodup_iff.mp g.nd⟩
  intro z hz
  rcases g.gen z hz with h|h|h|h|h <;> simp [h]

theorem swapJK {a x i j k} (g : S.Frame a x i j k) : S.Frame a x i k j := by
  refine ⟨g.ha,g.hx,g.hi,g.hk,g.hj,?_,
    ((((List.Perm.swap k j []).cons i).cons x).cons a).nodup_iff.mp g.nd⟩
  intro z hz
  rcases g.gen z hz with h|h|h|h|h <;> simp [h]

variable {f a x i j k : Int}

theorem noSecond (u : S.Isolated f a x) {h z} (hh : S.Atom h) (hz : S.Atom z)
    (ne : h≠a) : ¬ S.Single (f+h) z := by
  intro s
  have e := u.lone z hz h ⟨u.hf,hh,s⟩
  subst z
  exact ne (u.unique f h ⟨u.hf,hh,s⟩)

theorem forced (u : S.Isolated f a x) {h} (hh : S.Atom h) (ha : h≠a) (hx : h≠x) :
    S.Uses (f+h) a := by
  rw [S.reflection u.asy, show S.F-f=f by have := u.mid; omega]
  refine ⟨fun t => hx (u.fa h hh t), ?_⟩
  intro p
  have r := S.reflect u.asy p
  rw [show S.F-(f+h-a)=f+a-h by have := u.mid; omega] at r
  exact ha (u.unique _ h ⟨r,hh,by rw [Int.sub_add_cancel]; exact u.fa⟩)
theorem chooseIJ (u : S.Isolated f a x) (g : S.Frame a x i j k) :
    ∃ y z w, S.Frame a x y z w ∧ S.Uses (f+x) y ∧ S.Uses (f+x) z := by
  have ax := S.atSingle u.hf.1 u.ha u.fa
  have xa := S.opposite u.mid ax
  have xx := S.noLoop u.hf.1 x
  have ne : x≠a := by intro e; subst x; exact xx ax
  have two : ∀ z, S.Atom z → ¬ S.Single (f+x) z := fun _ hz => S.noSecond u g.hx hz ne
  by_cases xi : S.Uses (f+x) i
  · by_cases xj : S.Uses (f+x) j
    · exact ⟨_,_,_,g,xi,xj⟩
    by_cases xk : S.Uses (f+x) k
    · exact ⟨_,_,_,S.swapJK g,xi,xk⟩
    exfalso
    apply two i g.hi
    intro b hb ub
    rcases g.gen b hb with rfl|rfl|rfl|rfl|rfl
    · rfl
    · exact (xa ub).elim
    · exact (xx ub).elim
    · exact (xj ub).elim
    · exact (xk ub).elim
  · have use : ∀ z w, S.Atom z → (z=j ∧ w=k ∨ z=k ∧ w=j) → S.Uses (f+x) w := by
      intro z w hz eq
      apply Classical.byContradiction
      intro nw
      apply two z hz
      intro b hb ub
      rcases g.gen b hb with rfl|rfl|rfl|rfl|rfl
      · exact (xi ub).elim
      · exact (xa ub).elim
      · exact (xx ub).elim
      · rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · rfl
        · exact (nw ub).elim
      · rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact (nw ub).elim
        · rfl
    exact ⟨_,_,_,S.swapJK (S.swapIJ g),use k j g.hk (.inr ⟨rfl,rfl⟩),
      use j k g.hj (.inl ⟨rfl,rfl⟩)⟩

theorem orient (u : S.Isolated f a x) (g : S.Frame a x i j k)
    (xi : S.Uses (f+x) i) : S.Uses (f+i) j ∨ S.Uses (f+i) k := by
  by_cases t : S.Uses (f+i) j
  · exact .inl t
  right
  apply Classical.byContradiction
  intro n
  have nd := g.nd
  simp at nd
  apply S.noSecond u g.hi g.ha (Ne.symm nd.1.2.1)
  intro b hb ub
  rcases g.gen b hb with rfl|rfl|rfl|rfl|rfl
  · exact (S.noLoop u.hf.1 _ ub).elim
  · rfl
  · exact (S.opposite u.mid xi ub).elim
  · exact (t ub).elim
  · exact (n ub).elim

theorem chooseJK (u : S.Isolated f a x) (g : S.Frame a x i j k)
    (xi : S.Uses (f+x) i) (xj : S.Uses (f+x) j) :
    ∃ y z w, S.Frame a x y z w ∧ S.Uses (f+x) y ∧ S.Uses (f+x) z ∧
      S.Uses (f+z) w ∧ ¬ S.Uses (f+z) y := by
  by_cases ji : S.Uses (f+j) i
  · exact ⟨_,_,_,S.swapIJ g,xj,xi,(S.orient u g xi).resolve_left (S.opposite u.mid ji),
      S.opposite u.mid ji⟩
  exact ⟨_,_,_,g,xi,xj,(S.orient u (S.swapIJ g) xj).resolve_left ji,ji⟩

def Pattern (xk ij ik ki kx : Prop) :=
  (¬xk ∧ ij ∧ ¬ik ∧ ¬ki ∧ kx) ∨
  (¬xk ∧ ij ∧ ¬ik ∧ ki ∧ ¬kx) ∨
  (¬xk ∧ ij ∧ ¬ik ∧ ki ∧ kx) ∨
  (¬xk ∧ ¬ij ∧ ik ∧ ¬ki ∧ kx) ∨
  (¬xk ∧ ij ∧ ik ∧ ¬ki ∧ kx) ∨
  (xk ∧ ij ∧ ¬ik ∧ ki ∧ ¬kx)

theorem patterns {xk ij ik ki kx : Prop}
    (left : ij ∨ ik) (right : ki ∨ kx) (op : ik → ¬ki) (rev : xk → ¬kx) :
    Pattern xk ij ik ki kx := by
  by_cases t : ik
  · have n := op t
    have r := right.resolve_left n
    have v : ¬xk := fun e => rev e r
    by_cases h : ij
    · exact .inr (.inr (.inr (.inr (.inl ⟨v,h,t,n,r⟩))))
    exact .inr (.inr (.inr (.inl ⟨v,h,t,n,r⟩)))
  have h := left.resolve_right t
  by_cases v : xk
  · exact .inr (.inr (.inr (.inr (.inr ⟨v,h,t,right.resolve_right (rev v),rev v⟩))))
  by_cases w : ki
  · by_cases r : kx
    · exact .inr (.inr (.inl ⟨v,h,t,w,r⟩))
    exact .inr (.inl ⟨v,h,t,w,r⟩)
  exact .inl ⟨v,h,t,w,right.resolve_left w⟩
def Support (v : Int) (l : List Int) := ∀ b, S.Atom b → (S.Uses v b ↔ b ∈ l)

def Rows (f x i j k : Int) (X I J K : List Int) :=
  S.Support (f+x) X ∧ S.Support (f+i) I ∧ S.Support (f+j) J ∧ S.Support (f+k) K

def Six (f a x i j k : Int) :=
  S.Rows f x i j k [i,j] [a,j] [a,k] [a,x] ∨
  S.Rows f x i j k [i,j] [a,j] [a,k] [a,i] ∨
  S.Rows f x i j k [i,j] [a,j] [a,k] [a,x,i] ∨
  S.Rows f x i j k [i,j] [a,k] [a,k] [a,x] ∨
  S.Rows f x i j k [i,j] [a,j,k] [a,k] [a,x] ∨
  S.Rows f x i j k [i,j,k] [a,j] [a,k] [a,i]
set_option maxHeartbeats 2500000 in

theorem sixRows (u : S.Isolated f a x) (g : S.Frame a x i j k)
    (xi : S.Uses (f+x) i) (xj : S.Uses (f+x) j) (jk : S.Uses (f+j) k)
    (ji : ¬ S.Uses (f+j) i) : S.Six f a x i j k := by
  have nd := g.nd
  simp at nd
  rcases nd with ⟨⟨ax,ai,aj,ak⟩,⟨xi',xj',xk'⟩,⟨ij',ik'⟩,jk'⟩
  have ia := S.forced u g.hi (Ne.symm ai) (Ne.symm xi')
  have ja := S.forced u g.hj (Ne.symm aj) (Ne.symm xj')
  have ka := S.forced u g.hk (Ne.symm ak) (Ne.symm xk')
  have xa := S.opposite u.mid (S.atSingle u.hf.1 u.ha u.fa)
  have ix := S.opposite u.mid xi
  have jx := S.opposite u.mid xj
  have kj := S.opposite u.mid jk
  have loop := S.noLoop u.hf.1
  have alt : S.Uses (f+k) i ∨ S.Uses (f+k) x := by
    by_cases t : S.Uses (f+k) i
    · exact .inl t
    right
    apply Classical.byContradiction
    intro n
    apply S.noSecond u g.hk g.ha (Ne.symm ak)
    intro b hb ub
    rcases g.gen b hb with rfl|rfl|rfl|rfl|rfl
    · exact (t ub).elim
    · rfl
    · exact (n ub).elim
    · exact (kj ub).elim
    · exact (loop _ ub).elim
  have pr := patterns (S.orient u g xi) alt (S.opposite u.mid)
    (S.opposite (h:=x) (j:=k) u.mid)
  have xx := loop x
  have ii := loop i
  have jj := loop j
  have kk := loop k
  have xa' := Ne.symm ax
  have ia' := Ne.symm ai
  have ja' := Ne.symm aj
  have ka' := Ne.symm ak
  have ix' := Ne.symm xi'
  have jx' := Ne.symm xj'
  have kx' := Ne.symm xk'
  have ji' := Ne.symm ij'
  have ki' := Ne.symm ik'
  have kj' := Ne.symm jk'
  have rowj : S.Support (f+j) [a,k] := by
    intro b hb
    rcases g.gen b hb with rfl|rfl|rfl|rfl|rfl <;> simp [*]
  unfold Six
  rcases pr with h|h|h|h|h|h
  · left; refine ⟨?_,?_,rowj,?_⟩
    all_goals
      rcases h with ⟨s,t,v,w,y⟩
      intro b hb
      rcases g.gen b hb with rfl|rfl|rfl|rfl|rfl <;> simp [*]
  · right; left; refine ⟨?_,?_,rowj,?_⟩
    all_goals
      rcases h with ⟨s,t,v,w,y⟩
      intro b hb
      rcases g.gen b hb with rfl|rfl|rfl|rfl|rfl <;> simp [*]
  · right; right; left; refine ⟨?_,?_,rowj,?_⟩
    all_goals
      rcases h with ⟨s,t,v,w,y⟩
      intro b hb
      rcases g.gen b hb with rfl|rfl|rfl|rfl|rfl <;> simp [*]
  · right; right; right; left; refine ⟨?_,?_,rowj,?_⟩
    all_goals
      rcases h with ⟨s,t,v,w,y⟩
      intro b hb
      rcases g.gen b hb with rfl|rfl|rfl|rfl|rfl <;> simp [*]
  · right; right; right; right; left; refine ⟨?_,?_,rowj,?_⟩
    all_goals
      rcases h with ⟨s,t,v,w,y⟩
      intro b hb
      rcases g.gen b hb with rfl|rfl|rfl|rfl|rfl <;> simp [*]
  · right; right; right; right; right; refine ⟨?_,?_,rowj,?_⟩
    all_goals
      rcases h with ⟨s,t,v,w,y⟩
      intro b hb
      rcases g.gen b hb with rfl|rfl|rfl|rfl|rfl <;> simp [*]

theorem sixTables (u : S.Isolated f a x) :
    ∃ i j k, S.Frame a x i j k ∧ S.Six f a x i j k := by
  have ne : a≠x := by
    intro e
    have t := S.atSingle u.hf.1 u.ha u.fa
    rw [e] at t
    exact S.noLoop u.hf.1 x t
  obtain ⟨_,_,_,g⟩ := S.frameExists u.five u.ha u.hx ne
  obtain ⟨_,_,_,g,xi,xj⟩ := S.chooseIJ u g
  obtain ⟨i,j,k,g,xi,xj,jk,ji⟩ := S.chooseJK u g xi xj
  exact ⟨_,_,_,g,S.sixRows u g xi xj jk ji⟩

end P20.NS
