module

public import P20.Midpoint.Shift

@[expose] public section

namespace P20.NS
variable (S : NS)
variable {a x i j k f p q r s h b y z : Int} {m n : Nat}

theorem cutShort (_hy : S.Atom y) (hb : S.Atom b) (d : b≠y)
    (c : S.Critical y (n+1)) (v : S.Uses (mult y (m+1)) b) : n≤m := by
  apply Nat.le_of_not_lt
  intro l
  exact d (S.shortSingle c (by omega : m+1<n+1) b hb v)

theorem upperAt (hy : S.Atom y) (hr : S.PF r) (e : r+b=mult y n)
    (no : ¬ S.Uses (p+h) b) (v : S.mem (p+h-mult y m)) : m≤n := by
  apply Nat.le_of_not_lt
  intro l
  have u := S.diffMult hy.1 (Nat.le_of_lt l)
  have w := S.add v u
  have t := S.pos v
  have l' := strictMult hy.2.1 l
  exact no (S.via (hr.2 _ w (by omega)) (by omega : _=p+h-b))

theorem strictAt (u : S.Isolated f a x) (hh : S.Atom h) (ne : h≠a)
    (hy : S.Atom y) (hr : S.PF r) (e : r+b=mult y n)
    (c : S.Critical y (n+1)) (no : ¬ S.Uses (f+h) b)
    (v : S.mem (f+h-mult y m)) : m<n := by
  have le := S.upperAt hy hr e no v
  apply Nat.lt_of_not_ge
  intro l
  have eq := Nat.le_antisymm le l
  subst m
  have l := S.pos v
  have t : f+h=mult y n := by
    apply Classical.byContradiction
    intro g
    exact no (S.via (hr.2 _ v (by omega)) (by omega : _=f+h-b))
  exact S.noSecond u hh hy ne ((S.singleReturn u.hf.1 hh hy).mpr ⟨n,c,t⟩)

theorem sameInput (hy : S.Atom y) (hr : S.PF r) (hs : S.PF s) (d : r≠s)
    (e : r+b=mult y n) (v : S.mem (s+b-mult y m)) : m<n := by
  apply Nat.lt_of_not_ge
  intro l
  exact S.excludes hr hs d (S.via (S.add v (S.diffMult hy.1 l)) (by omega))

theorem critUse (u : S.Isolated f a x) (e : f+a=mult x m)
    (hb : S.Uses (f+x) b) : S.Uses (mult x (m+1)) b := by
  rw [nextMult]
  exact S.usesMore hb (S.via u.ha.1 (by omega))

theorem untilCrit (hy : S.Atom y) (t : S.Uses (mult y (n+1)) b)
    (no : ¬ S.Uses (p+h) b) (v : S.mem (p+h-mult y m)) : m≤n := by
  apply Nat.le_of_not_lt
  intro l
  have u := S.diffMult hy.1 (show n+1≤m from l)
  exact no (S.usesMore t (S.via (S.add v u) (by omega)))

theorem mustInput (u : S.Isolated f a x) (hh : S.Atom h) (ne : h≠a)
    (hy : S.Atom y) (d : y≠x) (th : S.Thick)
    (t : S.Support (f+h) [b,y]) (v : S.mem (f+h-mult y m))
    (big : ∀ n, S.Critical y (n+1) → n≤m) :
    ∃ r s n, S.P r ∧ S.P s ∧ r+s=S.F ∧ r≠f ∧ S.Single (r+b) y ∧
       r+b=mult y n ∧ S.Critical y (n+1) ∧ 2≤n ∧ n≤m := by
  obtain ⟨r,s,l,hr,hs,pair,df,hl,ly,w⟩ := S.outerPair u hy d
  obtain ⟨n,e,pn,c⟩ := S.longPower th hr.1 hl hy w
  have le := big n c
  have eq : l=b := by
    apply Classical.byContradiction
    intro k
    have no := S.notThere t hl (by simp [k,ly])
    exact Nat.not_lt_of_ge le (S.strictAt u hh ne hy hr.1 e c no v)
  subst l
  exact ⟨r,s,n,hr,hs,pair,df,w,e,c,pn,le⟩

theorem stepCycle {A P B Q : Nat} (u : S.Isolated f a x) (th : S.Thick)
    (hi : S.Atom i) (hj : S.Atom j) (hk : S.Atom k) (ia : i≠a) (ij : i≠j) (jx : j≠x)
    (ti : S.Support (f+i) [a,j])
    (ei : f+i=mult a A+mult j P) (ej : f+j=mult a B+mult k Q) (ab : A≤B) :
    ∃ r s n, S.P r ∧ S.P s ∧ r+s=S.F ∧ r≠f ∧ S.Single (r+a) j ∧
       r+a=mult j n ∧ S.Critical j (n+1) ∧ 2≤n ∧ n≤P := by
  apply S.mustInput u hi ia hj jx th ti
    (S.via (S.mult_mem u.ha.1 A) (by omega : _=f+i-mult j P))
  intro n c
  apply S.cutShort hj hi ij c
  unfold Uses
  rw [nextMult]
  exact S.via (S.add (S.diffMult u.ha.1 ab) (S.mult_mem hk.1 Q)) (by omega)
