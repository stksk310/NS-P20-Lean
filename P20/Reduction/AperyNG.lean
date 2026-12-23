module

public import P20.Reduction.Levels

@[expose] public section

namespace P20.NS
variable (S : NS) {c k g η θ n m w p : Int}

structure AlignedNG (c k g η θ n m : Int) : Prop extends S.PacketNG c k g where
  shared : S.UniformNG c k η
  order : (n=c ∧ m=k ∧ η=S.F ∧ θ=g) ∨ (n=k ∧ m=c ∧ η=g ∧ θ=S.F)
  hn : S.Atom n
  hm : S.Atom m
  he : S.PF η
  ht : S.PF θ
  first : η+n=S.F+c
  second : θ+m=S.F+c

theorem alignChoice (t : S.PacketNG c k g) (h : S.PF η) (u : S.UniformNG c k η) :
    ∃ θ n m, S.AlignedNG c k g η θ n m := by
  rcases S.residualLabel t h u with e|e
  · subst η
    exact ⟨g,c,k,t,u,Or.inl ⟨rfl,rfl,rfl,rfl⟩,t.left,t.right,h,t.label.1,rfl,t.eq.symm⟩
  · subst η
    exact ⟨S.F,k,c,t,u,Or.inr ⟨rfl,rfl,rfl,rfl⟩,t.right,t.left,h,S.lastPF,t.eq.symm,rfl⟩

theorem onlyTop (t : S.AlignedNG c k g η θ n m) (hp : S.PF p)
    (use : S.Uses (p+n) m) : p=θ := by
  have o := t.order
  have e := t.first
  have f := t.second
  unfold Uses at use
  by_cases a : p=η
  · rw [show p+n-m=θ by omega] at use
    exact (t.ht.1 use).elim
  by_cases b : p=θ
  · exact b
  have h : S.ExternalNG g p := ⟨⟨hp,by omega⟩,by omega⟩
  have q := S.uniformReflect t.toPacketNG h t.he t.shared
  have d := t.deletion _ q m t.hm (by
    unfold Uses; rw [show S.F+c-(η-p)-m=p+n-m by omega]; exact use)
  have := d.1
  have := d.2.1
  omega

theorem shiftedGap (t : S.AlignedNG c k g η θ n m) (sw : S.mem w) :
    ¬ S.mem (w+m-n) ↔ S.mem (θ+n-m-w) := by
  constructor
  · intro gap
    obtain ⟨p,hp,d⟩ := S.gapLift gap
    have l : S.Uses (p+n) m := by
      unfold Uses
      rw [show p+n-m=p-(w+m-n)+w by omega]
      exact S.add d sw
    have e := S.onlyTop t hp l
    rw [show θ+n-m-w=p-(w+m-n) by omega]
    exact d
  · intro h r
    have z := S.add h r
    rw [show θ+n-m-w+(w+m-n)=θ by omega] at z
    exact t.ht.1 z

theorem lastShift (t : S.AlignedNG c k g η θ n m) :
    S.mem (θ+n-m) ∧ S.Single (θ+n-m) m := by
  have o := t.order
  have lt := t.lt
  have e := t.first
  have f := t.second
  have m0 : S.mem (θ+n-m) := by
    have gap := S.excludes t.ht t.he (by omega)
    rw [show η-θ=0+m-n by omega] at gap
    simpa using (S.shiftedGap t S.zero).mp gap
  refine ⟨m0,?_⟩
  intro z hz u
  by_cases d : z=m
  · exact d
  apply False.elim
  have a : ¬ S.mem (z+m-n) := (S.shiftedGap t hz.1).mpr u
  by_cases b : z=n
  · rw [show z+m-n=m by omega] at a; exact a t.hm.1
  rw [show z+m-n=z+η-θ by omega] at a
  exact a (t.shared z hz (by omega) (by omega) _ t.ht)

theorem shiftPositive (t : S.AlignedNG c k g η θ n m) : 0<θ+n-m := by
  have d := S.pos (S.lastShift t).1
  have o := t.order
  have lt := t.lt
  have l := S.positive
  have e := t.eq
  have z := t.label.2
  have b := S.upper t.label.1
  apply Int.lt_of_not_ge
  intro no
  have u : S.UniformNG c k S.F := (show η=S.F by omega) ▸ t.shared
  apply t.fail
  intro p hp
  by_cases a : p=S.F
  · rw [show k+S.F-p=k by omega]; exact t.right.1
  by_cases y : p=g
  · rw [show k+S.F-p=g+k by omega]; exact t.label.1.2 _ t.right.1 t.right.2.1
  have q := S.uniformReflect t.toPacketNG (p:=p) ⟨⟨hp,a⟩,y⟩ S.lastPF u
  rw [show k+S.F-p=S.F-p+k by omega]
  exact q.1.1.2 _ t.right.1 t.right.2.1

theorem shiftPower (t : S.AlignedNG c k g η θ n m) :
    ∃ L : Nat, 2≤L ∧ S.F+c+n=mult m (L+1) ∧
      ∀ s, S.mem s → (¬ S.mem (s+m-n) ↔ ∃ j : Nat, j<L ∧ s=mult m j) := by
  obtain ⟨h,s⟩ := S.lastShift t
  obtain ⟨i,e⟩ := S.onlyMult h s
  have pos := S.shiftPositive t
  have nz : i≠0 := by intro a; rw [a] at e; simp at e; omega
  have f := t.second
  refine ⟨i+1,by omega,?_,?_⟩
  · rw [nextMult,nextMult]; omega
  intro x hx
  rw [S.shiftedGap t hx]
  constructor
  · intro u
    have w : S.Single x m := fun z hz l => s z hz (S.usesMore l u)
    obtain ⟨j,r⟩ := S.onlyMult hx w
    have := S.pos u
    refine ⟨j,?_,r⟩
    by_cases b : i<j
    · have := strictMult t.hm.2.1 b; omega
    · omega
  · rintro ⟨j,l,r⟩
    rw [e,r]; exact S.diffMult t.hm.1 (by omega)

theorem aperyNG (t : S.AlignedNG c k g η θ n m) (hw : S.mem w) :
    S.Ap n w ↔ S.mem (S.F+c-w) ∨ S.ExternalNG g (w-n) ∨
      (S.Uses w m ∧ S.mem (θ+n-w)) := by
  have o := t.order
  have e := t.first
  constructor
  · rintro ⟨_,gap⟩
    by_cases l : S.Uses w m
    · have b := (S.shiftedGap t l).mp (by rw [show w-m+m-n=w-n by omega]; exact gap)
      rw [show θ+n-m-(w-m)=θ+n-w by omega] at b
      exact .inr (.inr ⟨l,b⟩)
    by_cases a : S.mem (S.F+c-w)
    · exact .inl a
    obtain ⟨p,hp,d⟩ := S.gapLift a
    have h : S.ExternalNG g p := by
      have f := t.eq
      unfold Uses at l
      have x : p≠S.F := by
        intro i
        rcases o with u|u
        · rw [show p-(S.F+c-w)=w-n by omega] at d; exact gap d
        · rw [show p-(S.F+c-w)=w-m by omega] at d; exact l d
      refine ⟨⟨hp,x⟩,?_⟩
      intro i
      rcases o with u|u
      · rw [show p-(S.F+c-w)=w-m by omega] at d; exact l d
      · rw [show p-(S.F+c-w)=w-n by omega] at d; exact gap d
    have q := S.uniformReflect t.toPacketNG h t.he t.shared
    have := S.pos d
    by_cases b : p=S.F+c-w
    · rw [show w-n=η-p by omega]; exact .inr (.inl q)
    have z := q.1.1.2 _ d (by omega)
    rw [show η-p+(p-(S.F+c-w))=w-n by omega] at z
    exact (gap z).elim
  · intro h
    refine ⟨hw,?_⟩
    rcases h with a|a|a
    · intro b
      have z := S.add a b
      rw [show S.F+c-w+(w-n)=η by omega] at z
      exact t.he.1 z
    · exact a.1.1.1
    · intro b
      have z := S.add a.2 b
      rw [show θ+n-w+(w-n)=θ by omega] at z
      exact t.ht.1 z
end P20.NS
