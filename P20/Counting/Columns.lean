module

public import P20.Counting.GeneralUnit

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {g l : List Int} {z p : Int}

def TwoInputs (g : List Int) := ∀ z, S.Atom z → ∀ p h, S.Entry p h z → S.inp g (p+h)≤2

def color (p : Int) := min p (S.F-p)

theorem columnCap (hl : S.Complete l) (ng : g.Nodup) (atoms : ∀ b, b∈g ↔ S.Atom b)
    (two : S.TwoInputs g) (hz : S.Atom z) :
    S.degree l z+bit (S.CenterAt z)≤2 := by
  by_cases full : S.FullAt z
  · obtain ⟨q,b,u⟩ := full
    obtain ⟨k,_,mem,len⟩ := selectNum ng (fun t => S.P (q+b-t))
    have cap : k.length≤2 := by
      have v := two _ hz _ _ u
      unfold inp at v; omega
    let colors := k.map (fun t => S.color (q+b-t))
    have card : colors.length≤2 := by simpa [colors] using cap
    have included : ∀ p t, S.Entry p t z → S.color p ∈ colors := by
      intro p t e
      have w := S.sameColumn hz u e
      have eq : q+b-t=p := by omega
      have m := (mem t).mpr ⟨(atoms t).mpr e.2.1,by rw [eq]; exact e.1⟩
      exact List.mem_map.mpr ⟨t,m,by simp [eq]⟩
    obtain ⟨d,nd,md,n⟩ := selectNum hl.1 (fun p => S.Counted p z)
    have sub : ∀ p∈d, p∈colors := by
      intro p h
      obtain ⟨_,low,e⟩ := (md p).mp h
      unfold Low at low
      rcases e with ⟨t,w⟩|⟨t,w⟩
      · have v := included _ _ w
        rwa [show S.color p=p by unfold color; omega] at v
      have v := included _ _ w
      rwa [show S.color (S.F-p)=p by unfold color; omega] at v
    unfold degree
    rw [n]
    by_cases c : S.CenterAt z
    · rw [hit c]
      obtain ⟨f,t,m,e⟩ := c
      unfold Mid at m
      have v := included _ _ e
      rw [show S.color f=f by unfold color; omega] at v
      have nn : (f::d).Nodup := List.nodup_cons.mpr ⟨by
        intro h
        have a := ((md f).mp h).2.1
        unfold Low at a; omega,nd⟩
      have le := subLength _ _ nn (show ∀ p∈f::d, p∈colors by
        intro p h
        rcases List.mem_cons.mp h with rfl|w
        exact v
        exact sub p w)
      rw [List.length_cons] at le
      omega
    rw [miss c]
    have := subLength d colors nd sub
    omega
  have e : S.degree l z=0 := by
    apply numZero
    rintro p _ ⟨_,⟨b,w⟩|⟨b,w⟩⟩ <;> exact full ⟨_,_,w⟩
  have := (bitBounds (S.CenterAt z)).2
  omega

theorem thinWitness (ng : g.Nodup) (t : S.Thin l g p) :
    ∃ a b, a∈g ∧ b∈g ∧ a≠b ∧
      (∀ z∈g, S.Counted p z ↔ z=a ∨ z=b) ∧
      S.degree l a=1 ∧ ¬S.CenterAt a ∧ (S.degree l b≠1 ∨ S.CenterAt b) := by
  obtain ⟨two,one⟩ := t
  unfold seen at two
  unfold stamps at one
  obtain ⟨d,nd,e,len⟩ := selectNum ng (S.Counted p)
  obtain ⟨a,ha,ca,da,na⟩ := (numPos ng).mp (by omega :
    0<num g (fun z => S.Counted p z ∧ S.degree l z=1 ∧ ¬ S.CenterAt z))
  have m := List.perm_cons_erase ((e a).mpr ⟨ha,ca⟩)
  have s := m.length_eq
  obtain ⟨b,eq⟩ : ∃ b, d.erase a=[b] := by
    generalize d.erase a=w at *
    match w with
    | [b] => exact ⟨b,rfl⟩
    | [] | _::_::_ => simp only [List.length_cons,List.length_nil] at s; omega
  rw [eq] at m
  have q : ∀ z, z∈g ∧ S.Counted p z ↔ z=a ∨ z=b := by
    intro z
    rw [← e z,m.mem_iff]
    simp
  obtain ⟨hb,cb⟩ := (q b).mpr (.inr rfl)
  have ab : a≠b := by
    intro w
    have t : a∈d.erase a := by rw [eq]; simp [w]
    exact nd.not_mem_erase t
  refine ⟨a,b,ha,hb,ab,fun z hz => ⟨fun h => (q z).mp ⟨hz,h⟩,fun h => ((q z).mpr h).2⟩,da,na,?_⟩
  by_cases db : S.degree l b=1
  · right
    apply Classical.byContradiction
    intro no
    exact ab (numUnique (q:=fun z => S.Counted p z ∧ S.degree l z=1 ∧ ¬S.CenterAt z)
      ng (by omega) ha hb ⟨ca,da,na⟩ ⟨cb,db,no⟩)
  exact .inl db
theorem thinNN (hl : S.Complete l) (ng : g.Nodup) (hp : p∈l)
    (cap : ∀ z∈g, S.degree l z+bit (S.CenterAt z)≤2)
    (thin : S.Thin l g p) (low : S.budget l g p<4) :
    ∃ z∈g, S.Counted p z ∧ ¬S.CenterAt z ∧ ∃ q∈l, q≠p ∧ S.Counted q z := by
  obtain ⟨a,b,ha,hb,ab,h,da,_⟩ := S.thinWitness ng thin
  have ca := (h a ha).mpr (.inl rfl)
  have cb := (h b hb).mpr (.inr rfl)
  have one : S.solo l g p≤1 := by
    have := S.budgetSplit l g p
    have n := thin.1
    omega
  have db : S.degree l b≠1 := fun t =>
    ab (numUnique (q:=fun z => S.Counted p z ∧ S.degree l z=1) ng one ha hb ⟨ca,da⟩ ⟨cb,t⟩)
  have pos : 0<S.degree l b := (numPos hl.1).mpr ⟨p,hp,cb⟩
  have heavy : 1<S.degree l b := by omega
  have no : ¬S.CenterAt b := by
    intro m
    have u := cap b hb
    rw [hit m] at u
    omega
  obtain ⟨q,r,mq,mr,v,w,ne⟩ := numTwo hl.1 heavy
  refine ⟨b,hb,cb,no,?_⟩
  by_cases e : q=p
  · subst q; exact ⟨r,mr,ne.symm,w⟩
  exact ⟨q,mq,e,v⟩

def NNEnd (l g : List Int) (p : Int) :=
  S.Thin l g p ∧ ∃ z∈g, S.Counted p z ∧ ¬S.CenterAt z ∧ ∃ q∈l, q≠p ∧ S.Counted q z

structure Config (l g : List Int) : Prop where
  two : S.TwoInputs g
  center : ∀ p∈l, S.Mid p → ∃ z∈g, S.mark l z
  limit : num g S.CenterAt≤2
  twice : ∀ p∈l, S.Low p → 2≤S.seen g p
  stamp : ∀ p∈l, S.Low p → 1≤S.stamps l g p
  nn : ∀ p∈l, ∀ q∈l, S.NNEnd l g p → S.NNEnd l g q → p=q
  mn : l.length=5 → num g (S.mark l)=1 → num g S.CenterAt=2 → S.edge l →
    ∀ p∈l, S.Low p → ¬S.Thin l g p

theorem localOfConfig (hl : S.Complete l) (ng : g.Nodup) (atoms : ∀ b, b∈g ↔ S.Atom b)
    (cfg : S.Config l g) : S.Local l g := by
  have cap := fun z hz => S.columnCap hl ng atoms cfg.two ((atoms z).mp hz)
  refine ⟨cap,?_,cfg.twice,cfg.stamp,?_,?_⟩
  · by_cases h : 0<num l S.Mid
    · obtain ⟨p,hp,v⟩ := (numPos hl.1).mp h
      have pos := (numPos ng).mpr (cfg.center p hp v)
      have := S.centerCount hl
      omega
    have t := (numBounds g (S.mark l)).1
    omega
  · intro p hp q hq _ _ tp tq lp lq
    exact cfg.nn p hp q hq ⟨tp,S.thinNN hl ng hp cap tp lp⟩ ⟨tq,S.thinNN hl ng hq cap tq lq⟩
  · intro len one inc
    apply cfg.mn len one _ inc
    have high : 1<num g S.CenterAt := by
      apply Int.lt_of_not_ge
      intro small
      obtain ⟨x,hx,cx,dx⟩ := (numPos ng).mp (by omega : 0<num g (S.mark l))
      obtain ⟨z,hz,cz,dz⟩ := inc
      have e := numUnique ng small hx ((atoms z).mpr hz) cx cz
      subst z; omega
    have u := cfg.limit
    omega

def Frontier := ∀ S : NS, S.AS → ∀ l g, S.Complete l →
  (∀ z, z∈g ↔ S.Atom z) → g.Nodup → g.length=5 → 5≤l.length →
  (∀ y x, S.Atom y → S.Atom x → ¬ S.P (y-x)) → S.Config l g

theorem frontierAS (v : Frontier) : P20.ASBranch := by
  apply reduceAS
  intro S a l g hl atoms ng n big
  have five : S.Five := ⟨g,ng,n,atoms⟩
  exact S.localOfConfig hl ng atoms (v S a l g hl atoms ng n big
    (fun _ _ hy hx => S.noUnit five a hl big hy hx))

theorem frontierP20 (v : Frontier) (non : P20.NonASBranch) : P20.Goal :=
  P20.reduction.mpr ⟨frontierAS v,non⟩
end
end P20.NS
