module

public import P20.MissingColour.Shift107

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c p : Int} {k l : Nat} {L G : List Int}

structure Rect108 (a b x y c : Int) (k l : Nat) : Prop extends S.Frame a b x y c where
  xcrit : S.Critical x (k+1)
  ycrit : S.Critical y (l+1)
  kl : 2≤k
  ll : 2≤l
  xa : S.P (mult x k-a)
  xb : S.P (mult x k-b)
  ya : S.P (mult y l-a)
  yb : S.P (mult y l-b)
  eq : mult x k+mult y l=S.F+a+b
  ne : mult x k≠mult y l

theorem completeFrame108 (five : S.Five) (ha : S.Atom a) (hb : S.Atom b)
    (hx : S.Atom x) (hy : S.Atom y) (ab : a≠b) (ax : a≠x) (ay : a≠y)
    (bx : b≠x) (by' : b≠y) (xy : x≠y) : ∃ c, S.Frame a b x y c := by
  obtain ⟨i,j,f⟩ := S.frameTriple five ha hb hx ab ax bx
  have nd := f.nd
  simp at nd
  have h := f.gen y hy
  have g := f.gen
  rcases h with r|r|r|r|r
  · exact (ay r.symm).elim
  · subst i
    exact ⟨j,ha,hb,hx,hy,f.hx,fun z hz => by have := g z hz; omega,by simp; omega⟩
  · subst j
    exact ⟨i,ha,hb,hx,hy,f.ha,fun z hz => by have := g z hz; omega,by simp; omega⟩
  · exact (by' r.symm).elim
  · exact (xy r.symm).elim

theorem rectOfCross (t : S.LargeAS L G) (hx : S.Atom x) (hy : S.Atom y)
    (u : S.Entry p a x) (v : S.Entry (S.F-p) b y)
    (ab : a≠b) (r : S.P (p+a-b)) (d : p+a-b≠S.F-p) :
    ∃ c k l, S.Rect108 a b x y c k l := by
  have h : S.P (S.F-p+b-a) := by
    rw [show S.F-p+b-a=S.F-(p+a-b) by omega]
    exact S.reflect t.asym r
  have ax : a≠x := by
    intro e
    subst x
    exact S.noLoop u.1.1 _ (S.atSingle u.1.1 u.2.1 u.2.2)
  have by' : b≠y := by
    intro e
    subst y
    exact S.noLoop v.1.1 _ (S.atSingle v.1.1 v.2.1 v.2.2)
  have bx : b≠x := by
    intro e
    subst x
    exact r.1.1 (S.atSingle u.1.1 u.2.1 u.2.2)
  have ay : a≠y := by
    intro e
    subst y
    exact h.1.1 (S.atSingle v.1.1 v.2.1 v.2.2)
  have xy : x≠y := by
    intro e
    subst y
    have := S.sameColumn hx u v
    omega
  have five : S.Five := ⟨G,t.nd,t.len,t.atoms⟩
  obtain ⟨c,f⟩ := S.completeFrame108 five u.2.1 v.2.1 hx hy ab ax ay bx by' xy
  obtain ⟨hp,_,k,i,j⟩ := (S.entryIff hx).mp u
  obtain ⟨hq,_,l,m,n⟩ := (S.entryIff hy).mp v
  refine ⟨c,k,l,f,i,m,S.occupiedLong five t.asym t.complete t.big hx ⟨_,_,u⟩ i,
    S.occupiedLong five t.asym t.complete t.big hy ⟨_,_,v⟩ m,?_,?_,?_,?_,by omega,by omega⟩
  · rwa [← j,Int.add_sub_cancel]
  · rwa [← j]
  · rwa [← n]
  · rwa [← n,Int.add_sub_cancel]

theorem crossOfRect (t : S.Rect108 a b x y c k l) : ¬ S.NoCross := by
  intro nc
  have h := t.eq
  have u := (S.entryIff t.hi).mpr ⟨t.xa,t.ha,k,t.xcrit,by omega⟩
  have v := (S.entryIff t.hj).mpr ⟨t.yb,t.hx,l,t.ycrit,by omega⟩
  have e := t.nd
  simp at e
  have w := nc _ _ _ _ _ t.hi t.hj u (by
    rw [show S.F-(mult x k-a)=mult y l-b by omega];exact v) (by omega)
    (by rw [Int.sub_add_cancel];exact t.xb)
  have := t.ne
  omega
end P20.NS
