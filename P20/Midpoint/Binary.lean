module

public import P20.Midpoint.Charges

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS)
variable {l : List Int} {v x y h b p q r f : Int}

def Parallel (x p q : Int) := ∃ a b, p+mult x a=q+mult x b

theorem parallelRefl (x p : Int) : Parallel x p p := ⟨0,0,rfl⟩

theorem parallelSym (u : Parallel x p q) : Parallel x q p := by
  obtain ⟨a,b,e⟩ := u
  exact ⟨b,a,e.symm⟩

theorem parallelTrans (u : Parallel x p q) (w : Parallel x q r) : Parallel x p r := by
  obtain ⟨a,b,e⟩ := u
  obtain ⟨c,d,t⟩ := w
  exact ⟨a+c,b+d,by rw [mult_split,mult_split]; omega⟩

theorem parallelAdd (u : Parallel x p q) (r : Int) : Parallel x (p+r) (q+r) := by
  obtain ⟨a,b,e⟩ := u
  exact ⟨a,b,by omega⟩

theorem parallelReflected (u : Parallel x p q) (f : Int) : Parallel x (f-p) (f-q) := by
  obtain ⟨a,b,e⟩ := u
  exact ⟨b,a,by omega⟩

theorem parallelShift (u : Parallel x (p+h) (q+h)) : Parallel x p q := by
  obtain ⟨a,b,e⟩ := u
  exact ⟨a,b,by omega⟩

theorem parallelMem (hx : S.Atom x) (u : Parallel x p q) (l : q≤p) :
    S.mem (p-q) := by
  obtain ⟨a,b,e⟩ := u
  have h : a≤b := by
    apply Nat.le_of_not_lt
    intro k
    have := strictMult hx.2.1 k
    omega
  exact S.via (S.diffMult hx.1 h) (by omega)

theorem noParallel (hx : S.Atom x) (hp : S.PF p) (u : Parallel x p 0) : False := by
  have t := S.parallelMem hx u (by have := S.pfPositive hp; omega)
  exact hp.1 (by simpa using t)

theorem parallelPF (hx : S.Atom x) (hp : S.PF p) (hq : S.PF q) (u : Parallel x p q) :
    p=q := by
  apply Classical.byContradiction
  intro d
  by_cases l : q≤p
  · exact S.excludes hq hp (Ne.symm d) (S.parallelMem hx u l)
  exact S.excludes hp hq d (S.parallelMem hx (parallelSym u) (by omega))

theorem bothForm (hy : S.Atom y) (t : S.Both x y v) :
    ∃ A B, v=mult x A+mult y B+y := by
  have u := (t y hy).mpr (by simp)
  have w := S.via hy.1 (by omega : y=v-(v-y))
  obtain ⟨A,B,e⟩ := S.binaryWord u (fun _ => S.belowSupport w t)
  exact ⟨A,B,by omega⟩

theorem broadForm (hx : S.Atom x) (hy : S.Atom y) (t : S.Both x y v)
    (h : ¬S.Both x y (y+y)) (hp : S.P (y-x)) : ∃ n, v=mult x n+y := by
  obtain ⟨A,B,e⟩ := S.bothForm hy t
  by_cases b : B=0
  · rw [b,zeroMult] at e
    exact ⟨A,by omega⟩
  have c : S.mem (mult y B-y) := S.usesPow hy (by omega : 0<B)
  have l := S.via (S.add (S.mult_mem hx.1 A) c) (by omega : _=v-(y+y))
  exfalso
  apply h
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · exact S.belowSupport l t hz
  · rintro (rfl|rfl)
    · exact S.via (hp.1.2 y hy.1 hy.2.1) (by omega : _=y+y-z)
    · exact S.via hy.1 (by omega : _=z+z-z)

theorem broadCount (hl : S.Complete l) (hx : S.Atom x) (hy : S.Atom y)
    (h : ¬S.Both x y (y+y)) (hp : S.P (y-x)) (b : Int) :
    S.binaryCount l x y b≤1 := by
  apply numOne hl.1
  intro p pL q qL a c
  obtain ⟨m,e⟩ := S.broadForm hx hy a h hp
  obtain ⟨n,t⟩ := S.broadForm hx hy c h hp
  exact S.parallelPF hx ((hl.2 p).mp pL).1 ((hl.2 q).mp qL).1 ⟨n,m,by omega⟩

def Doubled (x y : Int) := ∃ m, y+y=mult x m
theorem doubledParallel (d : Doubled x y) : Parallel x (y+y) 0 := by
  obtain ⟨m,e⟩ := d
  exact ⟨0,m,by rw [zeroMult]; omega⟩

theorem parity (d : Doubled x y) (n : Nat) :
    Parallel x (mult y n) 0 ∨ Parallel x (mult y n) y := by
  induction n with
  | zero => exact .inl (parallelRefl _ _)
  | succ n ih =>
    rw [nextMult]
    rcases ih with a|a
    · right; simpa using parallelAdd a y
    exact .inl (parallelTrans (parallelAdd a y) (doubledParallel d))

theorem narrowForm (hy : S.Atom y) (d : Doubled x y) (t : S.Both x y v) :
    Parallel x v 0 ∨ Parallel x v y := by
  obtain ⟨A,B,e⟩ := S.bothForm hy t
  have r : Parallel x v (mult y (B+1)) := ⟨0,A,by rw [nextMult,zeroMult]; omega⟩
  exact (parity d (B+1)).imp (parallelTrans r) (parallelTrans r)

theorem neighborSym (d : Doubled x y) (w : Parallel x q (p+y)) :
    Parallel x p (q+y) := by
  have h := parallelAdd w y
  rw [Int.add_assoc] at h
  have t := parallelAdd (doubledParallel d) p
  rw [Int.add_comm (y+y),Int.zero_add] at t
  exact parallelSym (parallelTrans h t)

theorem neighborReflect (d : Doubled x y) (w : Parallel x q (p+y)) (f : Int) :
    Parallel x (f-q) (f-p+y) := by
  have u := parallelReflected (neighborSym d w) f
  have v := parallelAdd u y
  rw [show f-(q+y)+y=f-q by omega] at v
  exact parallelSym v

theorem neighborRelation (hy : S.Atom y) (hx : S.Atom x) (d : Doubled x y)
    (hp : S.PF p) (hq : S.PF q) (t : S.Both x y (p+h)) (u : S.Both x y (q+h))
    (ne : p≠q) : Parallel x q (p+y) := by
  have combine : ∀ {a b}, Parallel x (a+h) 0 → Parallel x (b+h) y → Parallel x b (a+y) := by
    intro a b ha hb
    have w := parallelAdd ha y
    rw [Int.zero_add,show a+h+y=a+y+h by omega] at w
    exact parallelShift (parallelTrans hb (parallelSym w))
  have same : ∀ {a}, Parallel x (p+h) a → Parallel x (q+h) a → False := by
    intro a ep eq
    exact ne (S.parallelPF hx hp hq (parallelShift (parallelTrans ep (parallelSym eq))))
  rcases S.narrowForm hy d t with a|a <;> rcases S.narrowForm hy d u with b|b
  · exact (same a b).elim
  · exact combine a b
  · exact neighborSym d (combine b a)
  · exact (same a b).elim
theorem narrowCount (hl : S.Complete l) (hx : S.Atom x) (hy : S.Atom y)
    (d : Doubled x y) (h : Int) : S.binaryCount l x y h≤2 := by
  by_cases e : 1<S.binaryCount l x y h
  · obtain ⟨p,q,mp,mq,t,u,n⟩ := numTwo hl.1 e
    have hp := ((hl.2 _).mp mp).1
    have hq := ((hl.2 _).mp mq).1
    have w := S.neighborRelation hy hx d hp hq t u n
    apply numAtMost hl.1 [p,q]
    intro z mz v
    by_cases eq : p=z
    · simp [eq]
    have hz := ((hl.2 _).mp mz).1
    have b := S.neighborRelation hy hx d hp hz t v eq
    have l := S.parallelPF hx hz hq (parallelTrans b (parallelSym w))
    simp [l]
  omega

theorem unitDistinct (hx : S.Atom x) (d : Doubled x y) (mid : f+f=S.F) :
    y-x≠f := by
  intro e
  obtain ⟨n,a⟩ := d
  exact S.noParallel hx S.lastPF ⟨2,n,by rw [show mult x 2=0+x+x from rfl]; omega⟩

theorem nonSpecial (hx : S.Atom x) (d : Doubled x y) (asym : S.AS)
    (mid : f+f=S.F) (_hp : S.P p) (hq : S.P q) (n : p≠q)
    (w : Parallel x q (p+y)) : p≠y-x ∧ p≠S.F-(y-x) ∧ p≠f := by
  have u : ∀ a b, Parallel x b (a+y) → S.PF b → a≠y-x := by
    intro a b t hb e
    obtain ⟨k,ek⟩ := d
    have m : Parallel x (a+y) 0 := ⟨1,k,by rw [show mult x 1=0+x from rfl]; omega⟩
    exact S.noParallel hx hb (parallelTrans t m)
  have h := neighborReflect d w S.F
  have z := (S.reflect asym hq).1
  refine ⟨u p q w hq.1,?_,?_⟩
  · have := u _ _ h z
    omega
  · intro t
    rw [show S.F-p=p by omega] at h
    have a := S.parallelPF hx hq.1 z (parallelTrans w (parallelSym h))
    omega

theorem fiveList {u v a b c : Int} (hl : S.Complete l) (small : l.length≤5)
    (nd : [u,v,a,b,c].Nodup) (hu : S.P u) (hv : S.P v) (ha : S.P a)
    (hb : S.P b) (hc : S.P c) (hp : S.P p) :
    p=u ∨ p=v ∨ p=a ∨ p=b ∨ p=c := by
  apply Classical.byContradiction
  intro no
  have m : [p,u,v,a,b,c].Nodup := List.nodup_cons.mpr ⟨by simpa using no,nd⟩
  have t := subLength _ l m (by
    intro x hx
    apply (hl.2 _).mpr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    exact hp
    exact hu
    exact hv
    exact ha
    exact hb
    exact hc)
  exact Nat.not_succ_le_self 5 (Nat.le_trans t small)

theorem doubleCovers (hl : S.Complete l) (small : l.length≤5) (hx : S.Atom x)
    (hy : S.Atom y) (d : Doubled x y) (asym : S.AS)
    (mid : f+f=S.F) (hf : S.P f) (p0 : S.P (y-x)) (hi : 1<S.binaryCount l x y h) :
    ∀ p, S.P p → p≠y-x → p≠S.F-(y-x) → p≠f → S.Both x y (p+h) := by
  obtain ⟨p,q,mp,mq,t,u,n⟩ := numTwo hl.1 hi
  have hp := (hl.2 _).mp mp
  have hq := (hl.2 _).mp mq
  have w := S.neighborRelation hy hx d hp.1 hq.1 t u n
  obtain ⟨a,b,c⟩ := S.nonSpecial hx d asym mid hp hq n w
  obtain ⟨a',b',c'⟩ := S.nonSpecial hx d asym mid hq hp n.symm (neighborSym d w)
  have e := S.unitDistinct hx d mid
  have nd : [y-x,S.F-(y-x),f,p,q].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]
    exact ⟨⟨by retain e mid; omega,e,Ne.symm a,Ne.symm a'⟩,
      ⟨by retain e mid; omega,Ne.symm b,Ne.symm b'⟩,⟨Ne.symm c,Ne.symm c'⟩,n,fun h => h⟩
  intro v hv g k j
  have z := S.fiveList hl small nd p0 (S.reflect asym p0) hf hp hq hv
  rcases ((z.resolve_left g).resolve_left k).resolve_left j with rfl|rfl
  · exact t
  exact u

theorem refShift (asym : S.AS) (hp : S.Both x y (p+h))
    (hq : S.Both x y (S.F-p+b)) (hh : S.Atom h) (hb : S.Atom b)
    (nh : h∉[x,y]) (nb : b∉[x,y]) : S.P (p+h-b) := by
  have a := S.notThere hp hb nb
  have z := S.notThere hq hh nh
  rcases S.partition asym (p+h-b) with v|v|v
  · exact (a v.1).elim
  · exact (z (S.via v.2.1 (by omega : _=S.F-p+b-h))).elim
  exact v.2.2

theorem notTwice (hl : S.Complete l) (small : l.length≤5) (hx : S.Atom x)
    (hy : S.Atom y) (d : Doubled x y) (asym : S.AS)
    (mid : f+f=S.F) (hf : S.P f) (p0 : S.P (y-x)) (hh : S.Atom h) (hb : S.Atom b)
    (nh : h∉[x,y]) (nb : b∉[x,y]) (ne : h≠b) :
    S.binaryCount l x y h≤1 ∨ S.binaryCount l x y b≤1 := by
  by_cases a : S.binaryCount l x y h≤1
  · exact Or.inl a
  right
  apply Int.le_of_not_gt
  intro v
  have t := Int.lt_of_not_ge a
  have uh := S.doubleCovers hl small hx hy d asym mid hf p0 t
  have ub := S.doubleCovers hl small hx hy d asym mid hf p0 v
  obtain ⟨p,q,mp,mq,ph,qh,n⟩ := numTwo hl.1 t
  have hp := (hl.2 _).mp mp
  have hq := (hl.2 _).mp mq
  have w := S.neighborRelation hy hx d hp.1 hq.1 ph qh n
  obtain ⟨c,e,j⟩ := S.nonSpecial hx d asym mid hp hq n w
  have pbar := S.reflect asym hp
  have pb := ub p hp c e j
  have c' : S.F-p≠y-x := by omega
  have e' : S.F-p≠S.F-(y-x) := by omega
  have j' : S.F-p≠f := by omega
  have t1 := S.refShift asym ph (ub _ pbar c' e' j') hh hb nh nb
  have t2 := S.refShift asym pb (uh _ pbar c' e' j') hb hh nb nh
  have p1 : S.Both x y (p+h-b+b) := by rw [Int.sub_add_cancel]; exact ph
  have p2 : S.Both x y (p+b-h+h) := by rw [Int.sub_add_cancel]; exact pb
  have q1 := S.neighborRelation hy hx d hp.1 t1.1 pb p1 (by omega)
  have q2 := S.neighborRelation hy hx d hp.1 t2.1 ph p2 (by omega)
  have eq := S.parallelPF hx t1.1 t2.1 (parallelTrans q1 (parallelSym q2))
  omega

end
end P20.NS
