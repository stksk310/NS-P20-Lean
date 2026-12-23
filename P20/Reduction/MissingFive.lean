module

public import P20.Reduction.SymRing

@[expose] public section

namespace P20.NS
variable (S : NS) {p : Int} {g : List Int} {x : Ix5 → Int}

theorem asRing (t : S.MutualFive g p) : ∃ x, S.RingFive x p := by
  obtain ⟨a,b,c,d,e,nd,atms,A,B,C,D,E⟩ := S.cycleOrder t
  let x : Ix5 → Int := fun i => [a,b,c,d,e].get i
  have cases5 : ∀ i : Ix5, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
  refine ⟨x,?_,?_,?_⟩
  · intro i
    apply atms
    exact List.get_mem [a,b,c,d,e] i
  · intro i j h
    simp at nd
    rcases cases5 i with r|r|r|r|r <;> subst i <;>
      rcases cases5 j with s|s|s|s|s <;> subst j <;>
      first | rfl | (simp only [show x 0=a from rfl,show x 1=b from rfl,show x 2=c from rfl,show x 3=d from rfl,show x 4=e from rfl] at h; grind)
  · intro i
    rcases cases5 i with r|r|r|r|r <;> subst i
    · exact A
    · exact B
    · exact C
    · exact D
    · exact E

theorem secondRing (t : S.MutualFive g p) (reg : S.RegularPair g p)
    (r : S.RingFive x p) : S.RingFive (fun i => x (2*i)) (S.F-p) := by
  have col (i j : Ix5) (neq : j≠i) (l : j≠i+4) (h : j≠i+1) :
      S.Uses (S.F-p+x i) (x j) := by
    have m := fun z => (t.atoms _).mpr (r.atom z)
    have d : x j≠x i := fun e => neq (r.distinct _ _ e)
    apply Classical.byContradiction
    intro no
    have v := (reg.2 _ (m j) _ (m i) d).mpr no
    exact S.ringForbid r i j l h (t.symm _ (m j) _ (m i) v)
  refine ⟨fun i => r.atom _,?_,?_⟩
  · intro i j e
    exact (by decide : ∀ i j : Ix5, 2*i=2*j → i=j) i j (r.distinct _ _ e)
  intro i
  let a := 2*(i+4)
  let b := 2*(i+1)
  have ab : x a≠x b := fun e => (by decide : ∀ i : Ix5, 2*(i+4)≠2*(i+1)) i (r.distinct _ _ e)
  have ha := col (2*i) a ((by decide : ∀ i : Ix5, 2*(i+4)≠2*i) i)
    ((by decide : ∀ i : Ix5, 2*(i+4)≠2*i+4) i) ((by decide : ∀ i : Ix5, 2*(i+4)≠2*i+1) i)
  have hb := col (2*i) b ((by decide : ∀ i : Ix5, 2*(i+1)≠2*i) i)
    ((by decide : ∀ i : Ix5, 2*(i+1)≠2*i+4) i) ((by decide : ∀ i : Ix5, 2*(i+1)≠2*i+1) i)
  obtain ⟨l,n,h,e⟩ := selectNum t.nd (S.Uses (S.F-p+x (2*i)))
  have sz := (reg.1 _ ((t.atoms _).mpr (r.atom (2*i)))).2
  unfold occ at sz
  have ma := (h _).mpr ⟨(t.atoms _).mpr (r.atom a),ha⟩
  have mb := (h _).mpr ⟨(t.atoms _).mpr (r.atom b),hb⟩
  intro z hz
  change S.Uses (S.F-p+x (2*i)) z ↔ z∈[x a,x b]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro u
    have mz := (h _).mpr ⟨(t.atoms _).mpr hz,u⟩
    apply Classical.byContradiction
    intro no
    have nd : [z,x a,x b].Nodup := by simp [ab]; grind
    have too := subLength _ l nd (by simp [ma,mb,mz])
    simp only [List.length_cons,List.length_nil] at too
    omega
  · rintro (d|d)
    · exact d.symm ▸ ha
    · exact d.symm ▸ hb

theorem missingAsymmetric (asym : S.AS) (atoms : ∀ a, a∈g ↔ S.Atom a)
    (nd : g.Nodup) (len : g.length=5) (hp : S.P p)
    (missing : S.Missing p) (other : S.Missing (S.F-p)) :
    ∃ a∈g, ∃ b∈g, S.Uses (p+a) b ∧ ¬ S.Uses (p+b) a := by
  apply Classical.byContradiction
  intro no
  have reg := (S.missingIff asym atoms nd len hp).mp ⟨missing,other⟩
  have t : S.MutualFive g p := ⟨nd,len,atoms,fun a h => (reg.1 a h).1,hp.1.1,
    fun a ha b hb u => Classical.byContradiction (fun v => no ⟨a,ha,b,hb,u,v⟩)⟩
  obtain ⟨x,r⟩ := S.asRing t
  exact S.dualFive r (S.secondRing t reg r) (fun _ => rfl) (by omega)
end P20.NS
