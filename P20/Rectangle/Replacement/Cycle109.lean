module

public import P20.Rectangle.Replacement.Mixed109

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c p q : Int} {k l u v : Nat}

theorem disjoint109 (f : S.Mix109 a b x y c k l u v) : a+b≠c+c := by
  intro e
  have h := f.eq
  have d := (S.mixPair109 f).2
  unfold Uses at d
  have k0 := S.diffMult f.hi.1 f.kl
  have l0 := S.diffMult f.hj.1 f.ll
  simp only [show (2:Nat)=1+1 by decide,nextMult,zeroMult] at k0 l0
  exact S.gap (S.via (S.add (S.add k0 l0) (S.add d d)) (by omega))

theorem crossC109 (f : S.Mix109 a b x y c k l u v)
    (hp : S.Outer108 a b x y k l p) (hq : S.Outer108 a b x y k l q)
    (e : p+q=S.F) : S.Uses (p+c) a ∨ S.Uses (p+c) b := by
  apply Classical.byContradiction
  intro no
  have nd := f.nd
  simp at nd
  have cx : c≠x := by omega
  have cy : c≠y := by omega
  have eq := f.eq
  have d := S.bare109 f hp.1 f.hk cx cy
    (fun n => no (.inl n)) (fun n => no (.inr n)) (S.noLoop hp.1.1 _)
  have r : ¬S.Uses (q+a) c ∧ ¬S.Uses (q+b) c := by
    unfold Uses
    rcases d with d|d
    · exact ⟨fun m => f.yb.1.1 (S.via m (by omega)),
        fun m => f.ya.1.1 (S.via m (by omega))⟩
    exact ⟨fun m => f.xb.1.1 (S.via m (by omega)),
      fun m => f.xa.1.1 (S.via m (by omega))⟩
  have s := S.hitRow109 f hq
  have z := S.hitRow109 f hp
  have e' : q+p=S.F := by omega
  have h := z.1.resolve_left (S.opposite e' (s.2.resolve_right r.2))
  have g := z.2.resolve_left (S.opposite e' (s.1.resolve_right r.1))
  have d' := S.bare109 f hq.1 f.hk cx cy (S.opposite e h) (S.opposite e g) (S.noLoop hq.1.1 _)
  have ne : p≠q := by intro he;subst q;exact r.1 h
  have := S.disjoint109 f
  omega

def Loop109 (p a b c : Int) :=
  S.Uses (p+a) b ∧ ¬S.Uses (p+a) c ∧
  S.Uses (p+b) c ∧ ¬S.Uses (p+b) a ∧
  S.Uses (p+c) a ∧ ¬S.Uses (p+c) b

theorem sixCycle109 {A B C D E F a b c d e f : Prop}
    (u : (A ∨ D) ∧ (B ∨ E) ∧ (C ∨ F))
    (v : (a ∨ d) ∧ (b ∨ e) ∧ (c ∨ f))
    (x : A → ¬e) (y : B → ¬f) (z : C → ¬d)
    (x' : a → ¬E) (y' : b → ¬F) (z' : c → ¬D) :
    ((A ∧ ¬D ∧ B ∧ ¬E ∧ C ∧ ¬F) ∧ (a ∧ ¬d ∧ b ∧ ¬e ∧ c ∧ ¬f)) ∨
    ((E ∧ ¬B ∧ D ∧ ¬A ∧ F ∧ ¬C) ∧ (e ∧ ¬b ∧ d ∧ ¬a ∧ f ∧ ¬c)) := by
  by_cases h : A
  · have b0 := v.2.1.resolve_right (x h)
    have C0 := u.2.2.resolve_right (y' b0)
    have a0 := v.1.resolve_right (z C0)
    have B0 := u.2.1.resolve_right (x' a0)
    have c0 := v.2.2.resolve_right (y B0)
    exact .inl ⟨⟨h,z' c0,B0,x' a0,C0,y' b0⟩,a0,z C0,b0,x h,c0,y B0⟩
  have D0 := u.1.resolve_left h
  have nc := fun m => z' m D0
  have f0 := v.2.2.resolve_left nc
  have nB := fun m => y m f0
  have E0 := u.2.1.resolve_left nB
  have na := fun m => x' m E0
  have d0 := v.1.resolve_left na
  have nC := fun m => z m d0
  have F0 := u.2.2.resolve_left nC
  have nb := fun m => y' m F0
  have e0 := v.2.1.resolve_left nb
  exact .inr ⟨⟨E0,nB,D0,h,F0,nC⟩,e0,nb,d0,na,f0,nc⟩

theorem mixedCycle109 (f : S.Mix109 a b x y c k l u v)
    (hp : S.Outer108 a b x y k l p) (hq : S.Outer108 a b x y k l q)
    (e : p+q=S.F) :
    (S.Loop109 p a b c ∧ S.Loop109 q a b c) ∨
    (S.Loop109 p b a c ∧ S.Loop109 q b a c) := by
  have s := S.hitRow109 f hp
  have t := S.hitRow109 f hq
  have e' : q+p=S.F := by omega
  exact sixCycle109 ⟨s.1,s.2.symm,S.crossC109 f hp hq e⟩
    ⟨t.1,t.2.symm,S.crossC109 f hq hp e'⟩
    (S.opposite e) (S.opposite e) (S.opposite e)
    (S.opposite e') (S.opposite e') (S.opposite e')
end P20.NS
