module

public import P20.Midpoint.Words

@[expose] public section

namespace P20.NS
variable (S : NS)
variable {a x i j k f r s : Int}

def Thick := ∀ z, S.Atom z → ∀ n, S.Critical z (n+1) → 2≤n

theorem longPower (th : S.Thick) {p h z} (hp : S.PF p) (hh : S.Atom h)
    (hz : S.Atom z) (w : S.Single (p+h) z) :
    ∃ n, p+h=mult z n ∧ 2≤n ∧ S.Critical z (n+1) := by
  obtain ⟨n,c,e⟩ := (S.singleReturn hp hh hz).mp w
  exact ⟨n,e,th z hz n c,c⟩

theorem outerPair (u : S.Isolated f a x) {y} (hy : S.Atom y) (d : y≠x) :
    ∃ r s b, S.P r ∧ S.P s ∧ r+s=S.F ∧ r≠f ∧ S.Atom b ∧ b≠y ∧ S.Single (r+b) y := by
  obtain ⟨r,b,e⟩ := u.full y hy
  refine ⟨r,S.F-r,b,e.1,S.reflect u.asy e.1,by omega,?_,e.2.1,?_,e.2.2⟩
  · intro a
    exact d (u.lone y hy b (a ▸ e))
  · intro a
    have t := S.atSingle e.1.1 e.2.1 e.2.2
    subst y
    exact S.noLoop e.1.1 b t

theorem forbid {p h z b} (v : S.Single (p+h) z) (hb : S.Atom b) (d : b≠z) :
    ¬ S.Uses (p+h) b := fun t => d (v b hb t)

theorem notThere {v b l} (u : S.Support v l) (hb : S.Atom b) (d : b∉l) :
    ¬ S.Uses v b := fun t => d ((u b hb).mp t)

theorem rowMinus {v : Int} (g : S.Frame a x i j k) {A X I J K : Nat}
    (e : v=word5 a x i j k A X I J K) :
    S.mem (v-mult a A) ∧ S.mem (v-mult x X) ∧ S.mem (v-mult i I) ∧
    S.mem (v-mult j J) ∧ S.mem (v-mult k K) := by
  unfold word5 at e
  have ha := S.mult_mem g.ha.1 A
  have hx := S.mult_mem g.hx.1 X
  have hi := S.mult_mem g.hi.1 I
  have hj := S.mult_mem g.hj.1 J
  have hk := S.mult_mem g.hk.1 K
  exact ⟨S.via (S.add (S.add (S.add hx hi) hj) hk) (by omega),
    S.via (S.add (S.add (S.add ha hi) hj) hk) (by omega),
    S.via (S.add (S.add (S.add ha hx) hj) hk) (by omega),
    S.via (S.add (S.add (S.add ha hx) hi) hk) (by omega),
    S.via (S.add (S.add (S.add ha hx) hi) hj) (by omega)⟩
theorem longSplit (th : S.Thick) {v y z} (hy : S.Atom y) (hz : S.Atom z)
    (d : y≠z) (t : S.Support v [y,z]) (sep : ¬ S.Together v y z) :
    (∃ n, v=mult y n ∧ 2≤n) ∧ ∃ m, v=mult z m ∧ 2≤m := by
  obtain ⟨n,c,e⟩ := S.separateStep hy hz d t sep
  have no : ¬S.Together v z y := fun b => sep (S.via b (by omega : v-z-y=v-y-z))
  obtain ⟨m,c',e'⟩ := S.separateStep hz hy d.symm (S.swapSupport t) no
  have h := th y hy n c
  have l := th z hz m c'
  exact ⟨⟨n+1,e,by omega⟩,m+1,e',by omega⟩

theorem onlyAX {v : Int} (ha : S.Atom a) (hx : S.Atom x)
    (t : S.Support v [a,x,i]) (h : S.Together v a x) (no : ¬S.mem (v-a-x-i)) :
    ∃ A X, v=mult a A+mult x X ∧ 0<A ∧ 0<X := by
  have less := S.via (S.add ha.1 hx.1) (by omega : a+x=v-(v-a-x))
  have l : ∀ b, S.Atom b → S.Uses (v-a-x) b → b=a ∨ b=x := by
    intro b hb u
    have q := (t b hb).mp (S.usesMore u less)
    simp at q
    exact q.imp_right (fun v => v.resolve_right (fun r => no (by subst b; exact u)))
  obtain ⟨A,X,e⟩ := S.binaryWord h l
  exact ⟨A+1,X+1,by rw [nextMult,nextMult]; omega,by omega,by omega⟩

end P20.NS
