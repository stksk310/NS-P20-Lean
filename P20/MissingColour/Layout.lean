module

public import P20.Reduction.GapFive

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {p q a x i j k b c : Int} {l : List Int}

def arc (p a b : Int) := bit (S.Uses (p+a) b)
def CyclicMid (p : Int) := ∃ a x i j k, S.Frame a x i j k ∧ S.Both x i (p+a) ∧
    S.Both i j (p+x) ∧ S.Both j k (p+i) ∧ S.Both a k (p+j) ∧ S.Both a x (p+k)

structure Chart (l : List Int) (p q : Int) : Prop where
  nd : l.Nodup
  atoms : ∀ a, a∈l ↔ S.Atom a
  hp : S.PF p
  hq : S.PF q
  gap : ¬ S.mem (p+q)
  reg : S.GapRegular l p q

theorem revChart (t : S.Chart l p q) : S.Chart l q p := by
  refine ⟨t.nd,t.atoms,t.hq,t.hp,by rw [Int.add_comm]; exact t.gap,
    fun h w => (t.reg.1 h w).symm,?_⟩
  intro h a z b ne
  have e := t.reg.2 z b h a (Ne.symm ne)
  exact ⟨fun r w => (e.mp w) r,fun r => Classical.byContradiction (fun d => r (e.mpr d))⟩

theorem arcOpp (t : S.Chart l p q) (ha : S.Atom a) (hb : S.Atom b) (d : a≠b) :
    S.arc q b a = 1-S.arc p a b := by
  have e := t.reg.2 a ((t.atoms _).mpr ha) b ((t.atoms _).mpr hb) d
  unfold arc
  by_cases h : S.Uses (p+a) b
  · rw [hit h,miss (e.mp h)]; omega
  · rw [miss h,hit (Classical.byContradiction (fun r => h (e.mpr r)))]; omega

theorem arcBounds (p a b) : 0≤S.arc p a b ∧ S.arc p a b≤1 := bitBounds _

theorem ofArcs (t : S.Chart l p q) (ha : S.Atom a) (hb : S.Atom b)
    (hc : S.Atom c) (ne : b≠c) (e : S.arc p a b=1) (f : S.arc p a c=1) :
    S.Both b c (p+a) := by
  obtain ⟨d,n,h,w⟩ := selectNum t.nd (S.Uses (p+a))
  have len := (t.reg.1 a ((t.atoms _).mpr ha)).1
  unfold occ at len
  have mb : b∈d := (h _).mpr ⟨(t.atoms _).mpr hb,by
    apply Classical.byContradiction; intro r; unfold arc at e; rw [miss r] at e; omega⟩
  have mc : c∈d := (h _).mpr ⟨(t.atoms _).mpr hc,by
    apply Classical.byContradiction; intro r; unfold arc at f; rw [miss r] at f; omega⟩
  intro z hz
  have eq : z∈d ↔ S.Uses (p+a) z := by rw [h]; simp [(t.atoms _).mpr hz]
  rw [← eq]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro mz
    apply Classical.byContradiction
    intro no
    have nd : [z,b,c].Nodup := by simp [ne]; grind
    have k := subLength _ d nd (by simp [mb,mc,mz])
    simp only [List.length_cons,List.length_nil] at k
    omega
  · rintro (h|h)
    · exact h.symm ▸ mb
    · exact h.symm ▸ mc

theorem frameCount (t : S.Chart l p q) (g : S.Frame a x i j k)
    {z} (hz : S.Atom z) :
    S.arc p z a+S.arc p z x+S.arc p z i+S.arc p z j+S.arc p z k=2 := by
  obtain ⟨d,n,h,w⟩ := selectNum t.nd (S.Uses (p+z))
  have len := (t.reg.1 z ((t.atoms _).mpr hz)).1
  have rel (r) : r∈[a,x,i,j,k] ↔ r∈l := by
    rw [t.atoms]; simp
    constructor
    · rintro (e|e|e|e|e) <;> subst r
      · exact g.ha
      · exact g.hx
      · exact g.hi
      · exact g.hj
      · exact g.hk
    · intro b; have := g.gen r b; grind
  have s := numExact (q:=S.Uses (p+z)) g.nd (d:=d) (by intro r; rw [rel,h]) n
  simp only [num,totCons,totNil] at s
  unfold arc
  unfold occ at len
  omega

theorem arcLoop (hp : S.PF p) (a) : S.arc p a a=0 :=
  miss (fun h => hp.1 (by simpa [Uses] using h))

theorem initialChart (t : S.Chart l p q) (five : S.Five)
    (ha : S.Atom a) (hx : S.Atom x) (ne : a≠x) (u : S.Uses (p+a) x) :
    ∃ i j k, S.Frame a x i j k ∧ S.arc p a i=1 := by
  obtain ⟨i,j,k,g⟩ := S.frameExists five ha hx ne
  have r := S.frameCount t g ha
  have e : S.arc p a x=1 := hit u
  have := S.arcLoop t.hp a
  have := S.arcBounds p a i
  have := S.arcBounds p a j
  have := S.arcBounds p a k
  by_cases h : S.arc p a i=1
  · exact ⟨_,_,_,g,h⟩
  by_cases b : S.arc p a j=1
  · exact ⟨_,_,_,S.swapIJ g,b⟩
  exact ⟨_,_,_,S.swapIJ (S.swapJK g),by omega⟩
end
end P20.NS
