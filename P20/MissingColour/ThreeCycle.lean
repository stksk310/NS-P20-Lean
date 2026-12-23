module

public import P20.MissingColour.Directed

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c i j k p : Int}
theorem cyclePacket (f : S.Frame a b i j k) (hp : S.PF p)
    (mid : S.Mid p) {I J K : Nat}
    (u : p+i=mult j J) (v : p+j=mult k K) (w : p+k=mult i I)
    (h : Int) (hh : S.Atom h) (hi : h≠i) (hj : h≠j) (hk : h≠k)
    (na : ¬S.Uses (p+h) a) (nb : ¬S.Uses (p+h) b) : False := by
  obtain ⟨r,s,t,e⟩ := S.extractijk_ f (hp.2 _ hh.1 hh.2.1) na nb
  simp only [word5,zeroMult,Int.zero_add] at e
  have xr := S.proper hh f.hk hk f.hi.1 w
    (S.via (S.add (S.mult_mem f.hj.1 s) (S.mult_mem f.hk.1 t))
    (by omega : mult j s+mult k t=p+h-mult i r))
  have ys := S.proper hh f.hi hi f.hj.1 u
    (S.via (S.add (S.mult_mem f.hi.1 r) (S.mult_mem f.hk.1 t))
    (by omega : mult i r+mult k t=p+h-mult j s))
  have zt := S.proper hh f.hj hj f.hk.1 v
    (S.via (S.add (S.mult_mem f.hi.1 r) (S.mult_mem f.hj.1 s))
    (by omega : mult i r+mult j s=p+h-mult k t))
  have m := S.add (S.add (S.usesDiff f.hi xr) (S.usesDiff f.hj ys)) (S.usesDiff f.hk zt)
  unfold Mid at mid
  exact S.gap (S.via (S.add m hh.1) (by omega))

theorem frameTriple (five : S.Five) (hi : S.Atom i) (hj : S.Atom j) (hk : S.Atom k)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) : ∃ a b, S.Frame a b i j k := by
  obtain ⟨r,s,t,f⟩ := S.frameExists five hi hj ij
  have nd := f.nd
  simp at nd
  rcases f.gen k hk with e|e|e|e|e
  · subst r
    refine ⟨s,t,f.hj,f.hk,hi,hj,hk,?_,by simp; grind⟩
    intro z hz
    have := f.gen z hz
    grind
  · exact (ik e.symm).elim
  · exact (jk e.symm).elim
  · subst s
    refine ⟨r,t,f.hi,f.hk,hi,hj,hk,?_,by simp; grind⟩
    intro z hz
    have := f.gen z hz
    grind
  · subst t
    refine ⟨r,s,f.hi,f.hj,hi,hj,hk,?_,by simp; grind⟩
    intro z hz
    have := f.gen z hz
    grind

theorem threeCycleImpossible (five : S.Five) (hp : S.PF p) (mid : S.Mid p)
    (hi : S.Atom i) (hj : S.Atom j) (hk : S.Atom k)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) {I J K : Nat}
    (u : p+i=mult j J) (v : p+j=mult k K) (w : p+k=mult i I) : False := by
  obtain ⟨a,b,f⟩ := S.frameTriple five hi hj hk ij ik jk
  have nd := f.nd
  simp at nd
  have own (z) : ¬S.Uses (p+z) z := fun r => hp.1 (by simpa [Uses] using r)
  by_cases d : S.Uses (p+a) b
  · exact S.cyclePacket f hp mid u v w b f.hx (by omega) (by omega) (by omega)
      (S.opposite mid d) (own b)
  · exact S.cyclePacket f hp mid u v w a f.ha (by omega) (by omega) (by omega) (own a) d

theorem singleCycle (five : S.Five) (mid : S.Mid p)
    (u : S.Entry p i j) (v : S.Entry p j k) (w : S.Entry p k i) : False := by
  have h {a b} (e : S.Entry p a b) : a≠b :=
    fun d => e.1.1.1 (S.via (S.atSingle e.1.1 e.2.1 e.2.2) (by omega))
  obtain ⟨_,_,_,_,a⟩ := (S.entryIff v.2.1).mp u
  obtain ⟨_,_,_,_,b⟩ := (S.entryIff w.2.1).mp v
  obtain ⟨_,_,_,_,c⟩ := (S.entryIff u.2.1).mp w
  exact S.threeCycleImpossible five u.1.1 mid u.2.1 v.2.1 w.2.1 (h u)
    (Ne.symm (h w)) (h v) a b c
end P20.NS
