module

public import P20.Reduction.DualFive

@[expose] public section

namespace P20.NS
variable (S : NS) {p : Int} {g : List Int}

structure MutualFive (g : List Int) (p : Int) : Prop where
  nd : g.Nodup
  len : g.length=5
  atoms : ∀ a, a∈g ↔ S.Atom a
  reg : ∀ a∈g, S.occ g (p+a)=2
  gap : ¬ S.mem p
  symm : ∀ a∈g, ∀ b∈g, S.Uses (p+a) b → S.Uses (p+b) a

theorem neighbors5 (t : S.MutualFive g p) {a} (ha : a∈g) :
    ∃ b c, b∈g ∧ c∈g ∧ b≠c ∧ b≠a ∧ c≠a ∧ S.Both b c (p+a) := by
  obtain ⟨l,n,h,e⟩ := selectNum t.nd (S.Uses (p+a))
  have z := t.reg _ ha
  unfold occ at z
  have len : l.length=2 := by omega
  have na : a∉l := fun u => t.gap (by simpa [Uses] using ((h a).mp u).2)
  match l with
  | [b,c] =>
    have x := ((h b).mp (by simp)).1
    have y := ((h c).mp (by simp)).1
    simp at n na
    refine ⟨b,c,x,y,n,Ne.symm na.1,Ne.symm na.2,?_⟩
    intro z hz
    rw [h]; simp [(t.atoms z).mpr hz]
  | [] | [_] | _::_::_::_ => simp at len

theorem next5 (t : S.MutualFive g p) {a b} (ha : a∈g) (hb : b∈g)
    (u : S.Uses (p+a) b) : ∃ c, c∈g ∧ c≠a ∧ c≠b ∧ S.Both a c (p+b) := by
  obtain ⟨v,w,x,y,d,i,j,h⟩ := S.neighbors5 t hb
  have r := (h a ((t.atoms a).mp ha)).mp (t.symm _ ha _ hb u)
  simp at r
  rcases r with e|e
  · subst v; exact ⟨w,y,Ne.symm d,j,h⟩
  · subst w
    refine ⟨v,x,d,i,?_⟩
    intro z hz
    rw [h z hz]; simp [or_comm]

theorem noClosed5 (t : S.MutualFive g p) (d : List Int) (n : d.Nodup)
    (lo : 3≤d.length) (hi : d.length≤4) (inc : ∀ x∈d, x∈g)
    (closed : ∀ x∈d, ∀ y∈g, S.Uses (p+x) y → y∈d) : False := by
  have ex : ∃ z∈g, z∉d := by
    apply Classical.byContradiction
    intro no
    have h := subLength g d t.nd (fun x hx => Classical.byContradiction
      (fun e => no ⟨x,hx,e⟩))
    have := t.len
    omega
  obtain ⟨z,hz,out⟩ := ex
  obtain ⟨a,b,ha,hb,ab,az,bz,w⟩ := S.neighbors5 t hz
  have oa : a∉d := fun f => out (closed _ f z hz
    (t.symm _ hz _ ha ((w _ ((t.atoms _).mp ha)).mpr (by simp))))
  have ob : b∉d := fun f => out (closed _ f z hz
    (t.symm _ hz _ hb ((w _ ((t.atoms _).mp hb)).mpr (by simp))))
  have nd : (a::b::z::d).Nodup := by simp [ab,az,bz,oa,ob,out,n]
  have h := subLength _ g nd (by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with e|e|e|e
    · exact e.symm ▸ ha
    · exact e.symm ▸ hb
    · exact e.symm ▸ hz
    · exact inc x e)
  simp only [List.length_cons] at h
  have := t.len
  omega

theorem second5 {x a b : Int} (w : S.Both a b x) (hb : S.Atom b) :
    S.Uses x b := (w _ hb).mpr (by simp)

theorem cycleOrder (t : S.MutualFive g p) :
    ∃ a b c d e, [a,b,c,d,e].Nodup ∧ (∀ z∈[a,b,c,d,e], S.Atom z) ∧
      S.Both e b (p+a) ∧ S.Both a c (p+b) ∧ S.Both b d (p+c) ∧
      S.Both c e (p+d) ∧ S.Both d a (p+e) := by
  obtain ⟨a,ha⟩ : ∃ a, a∈g := by
    have h := t.len
    cases g with
    | nil => simp at h
    | cons a l => exact ⟨a,by simp⟩
  obtain ⟨e,b,he,hb,eb,ea,ba,x⟩ := S.neighbors5 t ha
  have atom := fun z => (t.atoms z).mp
  obtain ⟨c,hc,ca,cb,y⟩ := S.next5 t ha hb (S.second5 x (atom _ hb))
  obtain ⟨d,hd,db,dc,z⟩ := S.next5 t hb hc (S.second5 y (atom _ hc))
  have ce : c≠e := by
    intro eq
    subst e
    have u := (x c (atom _ hc)).mpr (by simp)
    have v := (z a (atom _ ha)).mp (t.symm _ ha _ hc u)
    simp at v
    have ad : a=d := v.resolve_left (Ne.symm ba)
    subst d
    apply S.noClosed5 t [a,b,c] (by simp; grind) (by simp) (by simp)
    · simp [ha,hb,hc]
    intro i hi j hj h
    simp at hi
    rcases hi with r|r|r <;> subst i
    · have := (x j (atom _ hj)).mp h; simp_all only [List.mem_cons,List.not_mem_nil]; grind
    · have := (y j (atom _ hj)).mp h; simp_all only [List.mem_cons,List.not_mem_nil]; grind
    · have := (z j (atom _ hj)).mp h; simp_all only [List.mem_cons,List.not_mem_nil]; grind
  have da : d≠a := by
    intro eq
    subst d
    have v := (x c (atom _ hc)).mp (t.symm _ hc _ ha (S.second5 z (atom _ ha)))
    simp [ce,cb] at v
  obtain ⟨f,hf,fc,fd,w⟩ := S.next5 t hc hd (S.second5 z (atom _ hd))
  have de : d≠e := by
    intro eq
    subst e
    have v := (w a (atom _ ha)).mp (t.symm _ ha _ hd ((x d (atom _ hd)).mpr (by simp)))
    simp at v
    have af := v.resolve_left (Ne.symm ca)
    subst f
    apply S.noClosed5 t [a,b,c,d] (by simp; grind) (by simp) (by simp)
    · simp [ha,hb,hc,hd]
    intro i hi j hj h
    simp at hi
    rcases hi with r|r|r|r <;> subst i
    · have := (x j (atom _ hj)).mp h; simp at this ⊢; grind
    · have := (y j (atom _ hj)).mp h; simp at this ⊢; grind
    · have := (z j (atom _ hj)).mp h; simp at this ⊢; grind
    · have := (w j (atom _ hj)).mp h; simp at this ⊢; grind
  have all : ∀ v∈g, v=a ∨ v=b ∨ v=c ∨ v=d ∨ v=e := by
    intro v hv
    apply Classical.byContradiction
    intro no
    have nd : [v,a,b,c,d,e].Nodup := by simp; grind
    have h := subLength _ g nd (by simp [hv,ha,hb,hc,hd,he])
    simp [t.len] at h
  have fe : f=e := by
    have v := t.symm _ hd _ hf (S.second5 w (atom _ hf))
    have h := all _ hf
    by_cases i : f=a
    · subst f
      have := (x d (atom _ hd)).mp v; simp at this; grind
    by_cases i : f=b
    · subst f
      have := (y d (atom _ hd)).mp v; simp at this; grind
    grind
  subst f
  obtain ⟨j,hj,jd,je,m⟩ := S.next5 t hd he (S.second5 w (atom _ he))
  have v := (m a (atom _ ha)).mp (t.symm _ ha _ he ((x e (atom _ he)).mpr (by simp)))
  simp at v
  have aj := v.resolve_left (Ne.symm da)
  subst j
  exact ⟨a,b,c,d,e,by simp; grind,by simp [atom _ ha,atom _ hb,atom _ hc,atom _ hd,atom _ he],x,y,z,w,m⟩
end P20.NS
