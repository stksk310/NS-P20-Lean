module

public import P20.Rectangle.Replacement.Mid109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c p q z : Int} {k l u v i j : Nat}

structure Mix109 (a b x y c : Int) (k l u v : Nat) : Prop
    extends S.Rect108 a b x y c k l where
  swap : x+y=mult a (u+1)+mult c (v+1)

theorem mixAxis109 (f : S.Mix109 a b x y c k l u v) :
    S.Mix109 a b y x c l k u v :=
  ⟨S.flipAxis108 f.toRect108,by rw [Int.add_comm];exact f.swap⟩

theorem mixPair109 (f : S.Mix109 a b x y c k l u v) :
    S.Uses (x+y) a ∧ S.Uses (x+y) c := by
  have h := f.swap
  simp only [nextMult] at h
  have m := S.add (S.mult_mem f.ha.1 u) (S.mult_mem f.hk.1 v)
  unfold Uses
  exact ⟨S.via (S.add m f.hk.1) (by omega),S.via (S.add m f.ha.1) (by omega)⟩

theorem twoAxis109 (f : S.Mix109 a b x y c k l u v)
    (e : z=mult x i+mult y j) (h : 0<i) (g : 0<j) :
    S.Uses z a ∧ S.Uses z c := by
  have i0 := S.usesDiff f.hi h
  have j0 := S.usesDiff f.hj g
  simp only [Uses,zeroMult] at i0 j0
  have rest : S.mem (z-(x+y)) := S.via (S.add i0 j0) (by omega)
  exact ⟨S.usesMore (S.mixPair109 f).1 rest,S.usesMore (S.mixPair109 f).2 rest⟩

theorem pureAxis109 (f : S.Rect108 a b x y c k l)
    (hp : S.P p) (hz : S.Atom z) (ne : z≠x) (no : ¬S.Uses (p+z) a)
    (e : p+z=mult x i) : p+z=mult x k := by
  have le := S.untilCrit f.hi (n:=k)
    (by show S.Uses _ a;unfold Uses;rw [nextMult]
        exact S.via (f.xa.1.2 _ f.hi.1 f.hi.2.1) (by omega)) no
    (m:=i) (S.via S.zero (by omega))
  by_cases d : i=k
  · rw [e,d]
  have := S.shortSingle f.xcrit (show i+1<k+1 by omega) _ hz
    (by unfold Uses;rw [nextMult];exact S.via (hp.1.2 _ f.hi.1 f.hi.2.1) (by omega))
  omega

theorem bare109 (f : S.Mix109 a b x y c k l u v)
    (hp : S.P p) (hz : S.Atom z) (nx : z≠x) (ny : z≠y)
    (na : ¬S.Uses (p+z) a) (nb : ¬S.Uses (p+z) b) (nc : ¬S.Uses (p+z) c) :
    p+z=mult x k ∨ p+z=mult y l := by
  obtain ⟨i,j,e⟩ := S.extractij_ f.toFrame (hp.1.2 _ hz.1 hz.2.1) na nb nc
  simp only [word5,zeroMult,Int.zero_add,Int.add_zero] at e
  by_cases h : i=0
  · rw [h,zeroMult,Int.zero_add] at e
    exact .inr (S.pureAxis109 (S.flipAxis108 f.toRect108) hp hz ny na e)
  by_cases d : j=0
  · rw [d,zeroMult,Int.add_zero] at e
    exact .inl (S.pureAxis109 f.toRect108 hp hz nx na e)
  exact (na (S.twoAxis109 f e (by omega) (by omega)).1).elim

theorem hitRow109 (f : S.Mix109 a b x y c k l u v)
    (hp : S.Outer108 a b x y k l p) :
    (S.Uses (p+a) b ∨ S.Uses (p+a) c) ∧
    (S.Uses (p+b) a ∨ S.Uses (p+b) c) := by
  have nd := f.nd
  simp at nd
  obtain ⟨h,d,e,g,m⟩ := hp
  constructor
  · apply Classical.byContradiction
    intro no
    have := S.bare109 f h f.ha (by omega) (by omega) (S.noLoop h.1 _)
      (fun n => no (.inl n)) (fun n => no (.inr n))
    omega
  apply Classical.byContradiction
  intro no
  have := S.bare109 f h f.hx (by omega) (by omega) (fun n => no (.inl n))
    (S.noLoop h.1 _) (fun n => no (.inr n))
  omega
end P20.NS
