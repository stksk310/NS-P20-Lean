module

public import Std

@[expose] public section

namespace P20

/-- A cofinite submonoid of the nonnegative integers with a genuine last gap. -/
structure NS where
  mem : Int → Prop
  zero : mem 0
  pos : ∀ {a}, mem a → 0 ≤ a
  add : ∀ {a b}, mem a → mem b → mem (a+b)
  F : Int
  positive : 0 < F
  gap : ¬ mem F
  tail : ∀ {a}, F < a → mem a

namespace NS
variable (S : NS)
def Atom (a : Int) := S.mem a ∧ 0 < a ∧
  ∀ b c, S.mem b → S.mem c → a = b+c → b = 0 ∨ c = 0
def PF (p : Int) := ¬ S.mem p ∧ ∀ a, S.mem a → 0 < a → S.mem (p+a)
def P (p : Int) := S.PF p ∧ p ≠ S.F
def AS := ∀ p, ¬ S.mem p → ¬ S.mem (S.F-p) → S.PF p
def NG := ∀ h, S.Atom h → ∃ q, S.PF q ∧ ∀ p, S.PF p → S.mem (h+q-p)
def Five := ∃ G : List Int, G.Nodup ∧ G.length = 5 ∧ ∀ a, a ∈ G ↔ S.Atom a
def Bound (k : Nat) := ∀ L : List Int, L.Nodup → (∀ p ∈ L, S.PF p) → L.length ≤ k
def Z (v : Int) (w : List Int) := (∀ a ∈ w, S.Atom a) ∧ w.sum = v
def Uses (v z : Int) := S.mem (v-z)

theorem lastPF : S.PF S.F := ⟨S.gap, fun _ _ h => S.tail (by omega)⟩

theorem upper {p} (h : S.PF p) : p ≤ S.F := by
  exact Int.le_of_not_gt (fun e => h.1 (S.tail e))

theorem excludes {p q} (h : S.PF p) (k : S.PF q) (d : p ≠ q) :
    ¬ S.mem (q-p) := by
  intro e
  have := S.pos e
  have a := h.2 _ e (by omega)
  rw [show p+(q-p) = q by omega] at a
  exact k.1 a

theorem reflect (hs : S.AS) {p} (hp : S.P p) : S.P (S.F-p) := by
  have h := hp.1
  have a := S.upper h
  have b := hp.2
  have c : p ≠ 0 := fun e => h.1 (e.symm ▸ S.zero)
  refine ⟨hs _ (S.excludes h S.lastPF b) ?_, by omega⟩
  rw [show S.F-(S.F-p)=p by omega]
  exact h.1

theorem partition (hs : S.AS) (w : Int) :
    (S.mem w ∧ ¬ S.mem (S.F-w) ∧ ¬ S.P w) ∨
    (¬ S.mem w ∧ S.mem (S.F-w) ∧ ¬ S.P w) ∨
    (¬ S.mem w ∧ ¬ S.mem (S.F-w) ∧ S.P w) := by
  by_cases h : S.mem w
  · refine Or.inl ⟨h, ?_, fun k => k.1.1 h⟩
    intro e
    have a := S.add h e
    rw [show w+(S.F-w)=S.F by omega] at a
    exact S.gap a
  by_cases k : S.mem (S.F-w)
  · exact Or.inr (Or.inl ⟨h,k,fun a => S.excludes a.1 S.lastPF a.2 k⟩)
  refine Or.inr (Or.inr ⟨h,k,hs _ h k,?_⟩)
  intro e
  rw [e, Int.sub_self] at k
  exact k S.zero

theorem reflection (hs : S.AS) (p i j : Int) :
    S.Uses (p+i) j ↔ ¬ S.Uses (S.F-p+j) i ∧ ¬ S.P (p+i-j) := by
  unfold Uses
  rw [show S.F-p+j-i = S.F-(p+i-j) by omega]
  rcases S.partition hs (p+i-j) with h|h|h
  · exact ⟨fun _ => h.2, fun _ => h.1⟩
  · exact ⟨fun a => (h.1 a).elim, fun a => (a.1 h.2.1).elim⟩
  · exact ⟨fun a => (h.1 a).elim, fun a => (a.2 h.2.2).elim⟩

theorem asNG (h : S.AS) : S.NG := by
  intro a ha
  refine ⟨S.F,S.lastPF,?_⟩
  intro p hp
  by_cases e : p = S.F
  · rw [show a+S.F-p=a by omega]
    exact ha.1
  rw [show a+S.F-p=S.F-p+a by omega]
  exact (S.reflect h ⟨hp,e⟩).1.2 _ ha.1 ha.2.1


/-- Index of the first true term. -/
def First (R : Nat → Prop) (k : Nat) := R k ∧ ∀ n, n < k → ¬ R n

theorem least (R : Nat → Prop) (k : Nat) (hk : R k) : ∃ i, First R i := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ m, m < n ∧ R m
    · obtain ⟨m,l,r⟩ := h
      exact ih m l r
    · exact ⟨n,hk,fun m l r => h ⟨m,l,r⟩⟩

def line (u y : Int) : Nat → Int
  | 0 => u
  | n+1 => line u y n + y

theorem grows (u y : Int) (hy : 0 < y) (n : Nat) : u + (n : Int) ≤ line u y n := by
  induction n with
  | zero => simp [line]
  | succ n ih => rw [line]; omega

def Outside (u y z : Int) (n : Nat) := ¬ S.mem (S.F+z-line u y n)
def Reached (u y z : Int) (n : Nat) := S.mem (line u y n-z)

theorem boundary (u y z : Int) (hy : 0 < y) : ∃ k, First (S.Outside u y z) k := by
  let n := (S.F+z-u+1).toNat
  apply least _ n
  intro e
  have a := S.pos e
  have b := grows u y hy n
  dsimp [n] at a b
  omega

/-- k = M+1, so this includes the empty initial segment. -/
def OneStep := ∀ u y z, S.mem u → S.mem y → 0 < y → S.mem z → 0 < z →
  ∀ k, First (S.Outside u y z) k →
    (First (S.Reached u y z) k ∧ ¬ S.P (line u y k-z)) ∨
    (First (S.Reached u y z) (k+1) ∧ S.P (line u y k-z))

theorem uniform : S.AS ↔ S.OneStep := by
  constructor
  · intro hs u y z _ sy hy _ _ k hk
    have earlier : ∀ n, n < k → ¬ S.Reached u y z n := by
      intro n hn r
      apply hk.2 n hn
      intro m
      unfold Reached at r
      have a := S.add r m
      rw [show line u y n-z+(S.F+z-line u y n)=S.F by omega] at a
      exact S.gap a
    have out : ¬ S.mem (S.F-(line u y k-z)) := by
      rw [show S.F-(line u y k-z)=S.F+z-line u y k by omega]
      exact hk.1
    rcases S.partition hs (line u y k-z) with h|h|h
    · exact Or.inl ⟨⟨h.1,earlier⟩,h.2.2⟩
    · exact (out h.2.1).elim
    · refine Or.inr ⟨⟨?_,?_⟩,h.2.2⟩
      · unfold Reached
        rw [line,show line u y k+y-z=line u y k-z+y by omega]
        exact h.2.2.1.2 _ sy hy
      · intro n hn
        by_cases l : n=k
        · subst n
          exact h.1
        exact earlier n (by omega)
  · intro h w hw hc
    have wp : 0 < w := by
      by_cases l : w < 0
      · exact (hc (S.tail (by omega))).elim
      have a : w ≠ 0 := fun e => hw (e.symm ▸ S.zero)
      omega
    let z := S.F+1
    have sz : S.mem z := S.tail (by unfold z; omega)
    have pz : 0 < z := by have := S.positive; unfold z; omega
    have su : S.mem (w+z) := S.tail (by unfold z; omega)
    have b : First (S.Outside (w+z) z z) 0 := by
      refine ⟨?_,fun n hn => by omega⟩
      unfold Outside
      rw [line,show S.F+z-(w+z)=S.F-w by omega]
      exact hc
    rcases h _ _ _ su sz pz sz pz 0 b with a|a
    · have r := a.1.1
      unfold Reached at r
      rw [line,show w+z-z=w by omega] at r
      exact (hw r).elim
    · have r := a.2.1
      rw [line,show w+z-z=w by omega] at r
      exact r


theorem sumAppend (v w : List Int) : (v++w).sum = v.sum + w.sum := by
  induction v with
  | nil => simp
  | cons a v ih => rw [List.cons_append,List.sum_cons,ih,List.sum_cons]; omega

theorem factorNat (n : Nat) (hn : S.mem (n : Int)) :
    ∃ w, S.Z (n : Int) w := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : (n : Int)=0
    · exact ⟨[],fun _ e => by simp at e,by simp [h]⟩
    by_cases a : S.Atom (n : Int)
    · refine ⟨[n],?_,by simp⟩
      intro b hb
      simp at hb
      subst b
      exact a
    have decomp : ∃ b c, S.mem b ∧ S.mem c ∧ (n : Int)=b+c ∧ b≠0 ∧ c≠0 := by
      apply Classical.byContradiction
      intro bad
      apply a
      refine ⟨hn,by omega,?_⟩
      intro b c sb sc e
      by_cases z : b=0
      · exact Or.inl z
      by_cases t : c=0
      · exact Or.inr t
      exact (bad ⟨b,c,sb,sc,e,z,t⟩).elim
    obtain ⟨b,c,sb,sc,e,z,t⟩ := decomp
    have pb := S.pos sb
    have pc := S.pos sc
    have eb : (b.toNat : Int)=b := by omega
    have ec : (c.toNat : Int)=c := by omega
    obtain ⟨v,hv⟩ := ih b.toNat (by omega) (by rw [eb]; exact sb)
    obtain ⟨w,hw⟩ := ih c.toNat (by omega) (by rw [ec]; exact sc)
    refine ⟨v++w,?_,?_⟩
    · intro i hi
      rcases List.mem_append.mp hi with l|l
      · exact hv.1 i l
      · exact hw.1 i l
    · rw [sumAppend,hv.2,hw.2,eb,ec,e]

theorem factor {v} (h : S.mem v) : ∃ w, S.Z v w := by
  have hv := S.pos h
  have e : (v.toNat : Int)=v := by omega
  exact e ▸ S.factorNat v.toNat (by rw [e]; exact h)

theorem sumMem (w : List Int) (hw : ∀ a ∈ w, S.Atom a) : S.mem w.sum := by
  induction w with
  | nil => exact S.zero
  | cons a w ih =>
    rw [List.sum_cons]
    exact S.add (hw a (by simp)).1 (ih (fun b hb => hw b (by simp [hb])))

theorem fullSupport {v z} (hz : S.Atom z) :
    S.Uses v z ↔ ∃ w, S.Z v w ∧ z ∈ w := by
  constructor
  · intro u
    unfold Uses at u
    obtain ⟨w,hw⟩ := S.factor u
    refine ⟨z::w,⟨?_,?_⟩,by simp⟩
    · intro b hb
      rcases List.mem_cons.mp hb with h|h
      · exact h.symm ▸ hz
      · exact hw.1 b h
    · rw [List.sum_cons,hw.2]; omega
  · rintro ⟨w,⟨hw,rfl⟩,h⟩
    unfold Uses
    induction w with
    | nil => simp at h
    | cons b w ih =>
      have r : ∀ a ∈ w, S.Atom a := fun a ha => hw a (by simp [ha])
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with e|e
      · rw [show b+w.sum-z=w.sum by omega]
        exact S.sumMem w r
      · rw [show b+w.sum-z=b+(w.sum-z) by omega]
        exact S.add (hw b (by simp)).1 (ih e r)

theorem pfAtoms (p : Int) :
    S.PF p ↔ ¬ S.mem p ∧ ∀ a, S.Atom a → S.mem (p+a) := by
  constructor
  · exact fun h => ⟨h.1,fun _ ha => h.2 _ ha.1 ha.2.1⟩
  rintro ⟨g,h⟩
  refine ⟨g,?_⟩
  intro x sx px
  obtain ⟨w,hw,e⟩ := S.factor sx
  cases w with
  | nil => simp at e; omega
  | cons a w =>
    rw [List.sum_cons] at e
    rw [show p+x=p+a+w.sum by omega]
    exact S.add (h a (hw a (by simp))) (S.sumMem w (fun i l => hw i (by simp [l])))

theorem transfer (p r a i h : Int) (e : p+a=r+i) :
    S.Uses (p+h) i ↔ S.Uses (r+h) a := by
  unfold Uses
  rw [show p+h-i=r+h-a by omega]

theorem opposite {p q h j} (e : p+q=S.F) (l : S.Uses (p+h) j) :
    ¬ S.Uses (q+j) h := by
  intro r
  unfold Uses at l r
  have t := S.add l r
  rw [show p+h-j+(q+j-h)=S.F by omega] at t
  exact S.gap t


def mult (x : Int) (n : Nat) := line 0 x n

theorem mult_mem {x} (sx : S.mem x) (n : Nat) : S.mem (mult x n) := by
  unfold mult
  induction n with
  | zero => exact S.zero
  | succ n ih => exact S.add ih sx

theorem mult_split (x : Int) (m n : Nat) :
    mult x (m+n) = mult x m + mult x n := by
  unfold mult
  induction n with
  | zero => simp [line]
  | succ n ih => rw [Nat.add_succ,line,ih,line]; omega

theorem proper {p h a x : Int} {m n : Nat} (hh : S.Atom h) (ha : S.Atom a)
    (d : h ≠ a) (sx : S.mem x) (e : p+a=mult x m)
    (u : S.mem (p+h-mult x n)) : n < m := by
  apply Classical.byContradiction
  intro l
  have t := S.add u (S.mult_mem sx (n-m))
  have b := mult_split x m (n-m)
  rw [show m+(n-m)=n by omega] at b
  rcases hh.2.2 _ _ ha.1 t (by omega) with k|k
  · have := ha.2.1; omega
  · omega

theorem mixed {p q x y a b h : Int} {m n i j : Nat}
    (f : p+q=S.F) (e : p+a=mult x m) (g : p+b=mult y n) (r : q+x=mult y n)
    (ha : S.Atom a) (hb : S.Atom b) (hh : S.Atom h) (sx : S.mem x) (sy : S.mem y)
    (d : h ≠ a) (t : h ≠ b) (w : p+h=mult x i+mult y j) :
    S.Uses (q+a) h ∧ ¬ S.Uses (p+y) a := by
  have li := S.proper (n:=i) hh ha d sx e (by
    rw [show p+h-mult x i=mult y j by omega]; exact S.mult_mem sy j)
  have lj := S.proper (n:=j) hh hb t sy g (by
    rw [show p+h-mult y j=mult x i by omega]; exact S.mult_mem sx i)
  have u := mult_split x (i+1) (m-(i+1))
  have v := mult_split y (j+1) (n-(j+1))
  rw [show i+1+(m-(i+1))=m by omega,show mult x (i+1)=mult x i+x from rfl] at u
  rw [show j+1+(n-(j+1))=n by omega,show mult y (j+1)=mult y j+y from rfl] at v
  have l := S.add (S.mult_mem sx (m-(i+1))) (S.mult_mem sy (n-(j+1)))
  constructor
  · unfold Uses
    rw [show q+a-h=mult x (m-(i+1))+mult y (n-(j+1))+y by omega]
    exact S.add l sy
  · intro k
    unfold Uses at k
    have c := S.add (S.add l k) hh.1
    rw [show mult x (m-(i+1))+mult y (n-(j+1))+(p+y-a)+h=S.F by omega] at c
    exact S.gap c

def Critical (z : Int) (n : Nat) :=
  First (fun m => 0 < m ∧ ∃ w, S.Z (mult z m) w ∧ z ∉ w) n

theorem cancel {z : Int} {n m : Nat} {w : List Int}
    (h : S.Critical z n) (p : 0 < m) (a : S.Z (mult z m) w) (b : z ∉ w) :
    n ≤ m := by
  apply Nat.le_of_not_lt
  intro l
  exact h.2 m l ⟨p,w,a,b⟩

/-- This fiber counts multiplicity vectors, not orderings of the same word. -/
def Fiber (v : Int) (c : Int → Nat) :=
  ∃ w, S.Z v w ∧ ∀ a, c a = w.count a

theorem occurs {v z} (hz : S.Atom z) :
    S.Uses v z ↔ ∃ c, S.Fiber v c ∧ 0 < c z := by
  rw [S.fullSupport hz]
  constructor
  · rintro ⟨w,hw,l⟩
    exact ⟨fun a => w.count a,⟨w,hw,fun _ => rfl⟩,List.count_pos_iff.mpr l⟩
  · rintro ⟨c,⟨w,hw,e⟩,l⟩
    rw [e] at l
    exact ⟨w,hw,List.count_pos_iff.mp l⟩

theorem outside_next {u y z : Int} (sy : S.mem y) {k : Nat}
    (h : S.Outside u y z k) : S.Outside u y z (k+1) := by
  unfold Outside at *
  rw [line]
  intro e
  apply h
  rw [show S.F+z-line u y k=S.F+z-(line u y k+y)+y by omega]
  exact S.add e sy

theorem lastIndex {u y z : Int} (sy : S.mem y) {k : Nat}
    (hk : First (S.Outside u y z) k) (n : Nat) :
    S.mem (S.F+z-line u y n) ↔ n < k := by
  constructor
  · intro e
    apply Classical.byContradiction
    intro l
    have all : ∀ d, S.Outside u y z (k+d) := by
      intro d
      induction d with
      | zero => exact hk.1
      | succ d ih => exact S.outside_next sy ih
    have no := all (n-k)
    rw [show k+(n-k)=n by omega] at no
    exact no e
  · intro l
    exact Classical.byContradiction (hk.2 n l)

end NS

def Goal := ∀ S : NS, S.Five → S.NG → S.Bound 5 ∧ (¬ S.AS → S.Bound 4)
def ASBranch := ∀ S : NS, S.Five → S.AS → S.Bound 5
def NonASBranch := ∀ S : NS, S.Five → S.NG → ¬ S.AS → S.Bound 4

theorem reduction : Goal ↔ ASBranch ∧ NonASBranch := by
  constructor
  · intro h
    exact ⟨fun S f a => (h S f (S.asNG a)).1,fun S f g => (h S f g).2⟩
  · rintro ⟨a,b⟩ S f g
    refine ⟨?_,b S f g⟩
    by_cases h : S.AS
    · exact a S f h
    intro L d p
    have := b S f g h L d p
    omega

#print axioms NS.occurs
#print axioms NS.lastIndex
#print axioms NS.uniform
#print axioms NS.fullSupport
#print axioms NS.pfAtoms
#print axioms NS.mixed
#print axioms NS.cancel
#print axioms reduction
end P20

namespace P20
/-- E102-R arithmetic only. Shortage and surplus are in half-units. -/
theorem weightLimit (pairs mid marks occupied shortage surplus : Nat)
    (midOne : mid ≤ 1) (marked : mid ≤ marks) (cols : occupied ≤ 5)
    (nn : shortage ≤ 1)
    (balance : 4*pairs + 2*marks + surplus = 2*occupied + shortage)
    (large : 5 ≤ 2*pairs + mid) :
    pairs = 2 ∧ mid = 1 ∧ marks = 1 ∧ occupied = 5 ∧ shortage = surplus := by
  omega

theorem weightEnd (pairs mid marks occupied shortage surplus : Nat)
    (midOne : mid ≤ 1) (marked : mid ≤ marks) (cols : occupied ≤ 5)
    (nn : shortage ≤ 1)
    (balance : 4*pairs + 2*marks + surplus = 2*occupied + shortage)
    (incident : Prop)
    (mn : mid = 1 → marks = 1 → pairs = 2 → incident → shortage = 0)
    (neighbor : mid = 1 → marks = 1 → pairs = 2 → incident → 0 < surplus)
    (isolated : mid = 1 → marks = 1 → occupied = 5 → ¬ incident → 2*pairs+mid = 3) :
    2*pairs+mid ≤ 4 := by
  apply Classical.byContradiction
  intro l
  obtain ⟨n,d,m,a,t⟩ := weightLimit pairs mid marks occupied shortage surplus
    midOne marked cols nn balance (by omega)
  by_cases h : incident
  · have := mn d m n h
    have := neighbor d m n h
    omega
  · have := isolated d m a h
    omega

#print axioms weightEnd
end P20
namespace P20.NS
variable (S : NS)
def Ap (z v : Int) := S.mem v ∧ ¬ S.mem (v-z)
def MaxAp (z v : Int) := S.Ap z v ∧ ∀ w, S.Ap z w → S.mem (w-v) → w=v

theorem apDecomposition (h : S.AS) (z v : Int) :
    S.Ap z v ↔ S.mem v ∧ (S.mem (S.F+z-v) ∨ S.P (v-z)) := by
  rw [show S.F+z-v=S.F-(v-z) by omega]
  unfold Ap
  rcases S.partition h (v-z) with a|a|a
  · simp [a.1,a.2.1,a.2.2]
  · simp [a.1,a.2.1]
  · simp [a.1,a.2.2]

theorem maxApPF {z : Int} (sz : S.mem z) (hz : 0 < z) (p : Int) :
    S.MaxAp z (p+z) ↔ S.PF p := by
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    rw [show p+z-z=p by omega] at b
    refine ⟨b,?_⟩
    intro x sx hx
    apply Classical.byContradiction
    intro d
    have e : S.Ap z (p+z+x) := by
      refine ⟨S.add a sx,?_⟩
      rw [show p+z+x-z=p+x by omega]
      exact d
    have t := c _ e (by rw [show p+z+x-(p+z)=x by omega]; exact sx)
    omega
  · intro hp
    refine ⟨⟨hp.2 _ sz hz,by rw [show p+z-z=p by omega]; exact hp.1⟩,?_⟩
    intro w hw d
    have := S.pos d
    by_cases e : w = p+z
    · exact e
    have a := hp.2 _ d (by omega)
    rw [show p+(w-(p+z))=w-z by omega] at a
    exact (hw.2 a).elim

theorem subLength (L M : List Int) (nd : L.Nodup)
    (inc : ∀ p ∈ L, p ∈ M) : L.length ≤ M.length := by
  induction L generalizing M with
  | nil => simp
  | cons x l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    have xm := inc x (by simp)
    have h := ih (M.erase x) b (by
      intro y hy
      have d : y ≠ x := by intro e; subst y; exact a hy
      exact (List.mem_erase_of_ne d).mpr (inc y (by simp [hy])))
    rw [List.length_erase_of_mem xm] at h
    cases M with
    | nil => simp at xm
    | cons m ms => simp only [List.length_cons] at h ⊢; omega

theorem coverBound {z} (sz : S.mem z) (hz : 0 < z) (labels : List Int)
    (tops : ∀ q ∈ labels, S.Ap z (q+z))
    (cover : ∀ v, S.Ap z v → ∃ q ∈ labels, S.mem (q+z-v)) :
    S.Bound labels.length := by
  intro L nd pf
  apply subLength L labels nd
  intro p hp
  have a := (S.maxApPF sz hz p).mpr (pf p hp)
  obtain ⟨q,hq,d⟩ := cover _ a.1
  have e := a.2 _ (tops q hq) d
  rw [show p=q by omega]
  exact hq

theorem boundFour {z r f s} (sz : S.mem z) (hz : 0 < z)
    (hr : S.PF r) (hf : S.PF f) (hs : S.PF s)
    (cover : ∀ v, S.Ap z v → S.mem (r+z-v) ∨ S.mem (f+z-v) ∨
        S.mem (s+z-v) ∨ S.mem (S.F+z-v)) : S.Bound 4 := by
  apply S.coverBound sz hz [r,f,s,S.F]
  · intro q hq
    apply ((S.maxApPF sz hz q).mpr _).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h|h|h|h <;> subst q
    · exact hr
    · exact hf
    · exact hs
    · exact S.lastPF
  · intro v hv
    rcases cover v hv with h|h|h|h
    · exact ⟨r,by simp,h⟩
    · exact ⟨f,by simp,h⟩
    · exact ⟨s,by simp,h⟩
    · exact ⟨S.F,by simp,h⟩
end P20.NS
namespace P20.NS
variable (S : NS)
def val4 (a x j k : Int) (A X J K : Nat) :=
  mult a A + mult x X + mult j J + mult k K

theorem diffMult {x : Int} (sx : S.mem x) {m n : Nat} (h : m ≤ n) :
    S.mem (mult x n - mult x m) := by
  have e := mult_split x m (n-m)
  rw [show m+(n-m)=n by omega] at e
  rw [show mult x n - mult x m = mult x (n-m) by omega]
  exact S.mult_mem sx _

theorem apWord {a x j k z : Int}
    (gen : ∀ g, S.Atom g → g=z ∨ g=a ∨ g=x ∨ g=j ∨ g=k)
    {v} (hv : S.Ap z v) : ∃ A X J K, v = val4 a x j k A X J K := by
  obtain ⟨w,hw,e⟩ := S.factor hv.1
  subst v
  induction w with
  | nil => exact ⟨0,0,0,0,rfl⟩
  | cons b w ih =>
    have bw := hw b (by simp)
    have h : ∀ i ∈ w, S.Atom i := fun i hi => hw i (by simp [hi])
    have sw := S.sumMem w h
    rw [List.sum_cons] at hv ⊢
    have tw : S.Ap z w.sum := by
      refine ⟨sw,?_⟩
      intro t
      apply hv.2
      rw [show b+w.sum-z=b+(w.sum-z) by omega]
      exact S.add bw.1 t
    obtain ⟨A,X,J,K,d⟩ := ih h tw
    unfold val4 mult at d ⊢
    rcases gen b bw with l|l|l|l|l
    · exact (hv.2 (by rw [show b+w.sum-z=w.sum by omega]; exact sw)).elim
    · exact ⟨A+1,X,J,K,by rw [line]; omega⟩
    · exact ⟨A,X+1,J,K,by rw [line]; omega⟩
    · exact ⟨A,X,J+1,K,by rw [line]; omega⟩
    · exact ⟨A,X,J,K+1,by rw [line]; omega⟩

theorem boxes {a x j k z r f s : Int} {B m d : Nat}
    (sz : S.mem z) (hz : 0 < z)
    (sa : S.mem a) (sx : S.mem x) (sj : S.mem j) (sk : S.mem k)
    (gen : ∀ g, S.Atom g → g=z ∨ g=a ∨ g=x ∨ g=j ∨ g=k)
    (hr : S.PF r) (hf : S.PF f) (hs : S.PF s)
    (er : r+z=val4 a x j k 0 0 2 0)
    (ef : f+z=val4 a x j k B 0 1 0)
    (es : s+z=val4 a x j k (2*B) 0 0 0)
    (ek : S.F+z=val4 a x j k (2*B-1) 0 0 d)
    (ex : S.F+z=val4 a x j k (B-1) m 1 0)
    (bad : ∀ A X J K, (A,X,J,K) ∈
      [(2*B+1,0,0,0),(0,m+1,0,0),(0,0,0,d+1),(2*B,0,0,1),
       (B,1,0,0),(0,0,1,1),(0,1,0,1)] →
         S.Uses (val4 a x j k A X J K) z) : S.Bound 4 := by
  apply S.boundFour sz hz hr hf hs
  intro v hv
  obtain ⟨A,X,J,K,e⟩ := S.apWord gen hv
  let V := val4 a x j k
  have mono : ∀ {u w t l U W T L : Nat}, u ≤ U → w ≤ W → t ≤ T → l ≤ L →
      S.mem (V U W T L - V u w t l) := by
    intro u w t l U W T L hu hw ht hl
    have g := S.add (S.add (S.diffMult sa hu) (S.diffMult sx hw))
      (S.add (S.diffMult sj ht) (S.diffMult sk hl))
    unfold V val4
    exact (show ∀ u v : Int, S.mem u → u=v → S.mem v from fun u v h l => l ▸ h) _ _ g (by omega)
  have no : ∀ u w t l, S.Uses (V u w t l) z →
      ¬ (u ≤ A ∧ w ≤ X ∧ t ≤ J ∧ l ≤ K) := by
    rintro u w t l h ⟨i,o,p,q⟩
    unfold Uses at h
    have g := S.add (mono i o p q) h
    apply hv.2
    change v = V A X J K at e
    rw [show v-z=V A X J K - V u w t l + (V u w t l - z) by omega]
    exact g
  have top : ∀ p u w t l, S.PF p → p+z=V u w t l →
      u ≤ A → w ≤ X → t ≤ J → l ≤ K → S.mem (p+z-v) := by
    intro p u w t l hp eq i o b c
    have h := ((S.maxApPF sz hz p).mpr hp).2 v hv (by rw [eq,e]; exact mono i o b c)
    rw [show p+z-v=0 by omega]
    exact S.zero
  have ca := no _ _ _ _ (bad (2*B+1) 0 0 0 (by simp))
  have cx := no _ _ _ _ (bad 0 (m+1) 0 0 (by simp))
  have ck := no _ _ _ _ (bad 0 0 0 (d+1) (by simp))
  have ak := no _ _ _ _ (bad (2*B) 0 0 1 (by simp))
  have ax := no _ _ _ _ (bad B 1 0 0 (by simp))
  have jk := no _ _ _ _ (bad 0 0 1 1 (by simp))
  have xk := no _ _ _ _ (bad 0 1 0 1 (by simp))
  by_cases h : 2 ≤ J
  · exact Or.inl (top r _ _ _ _ hr er (by omega) (by omega) h (by omega))
  right
  by_cases l : B ≤ A ∧ 1 ≤ J
  · exact Or.inl (top f _ _ _ _ hf ef l.1 (by omega) l.2 (by omega))
  right
  by_cases t : 0 < K
  · right; rw [ek,e]; apply mono <;> omega
  by_cases u : X = 0 ∧ J = 0
  · left; rw [es,e]; apply mono <;> omega
  right; rw [ex,e]; apply mono <;> omega
end P20.NS
namespace P20.NS
variable (S : NS)

theorem repeatWord (z : Int) (n : Nat) (hz : S.Atom z) :
    ∃ w, S.Z (mult z n) w ∧ ∀ b ∈ w, b=z := by
  induction n with
  | zero => exact ⟨[],⟨fun _ h => by simp at h, rfl⟩,fun _ h => by simp at h⟩
  | succ n ih =>
    obtain ⟨w,hw,l⟩ := ih
    refine ⟨z::w,⟨?_,?_⟩,?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with e|e
      · exact e.symm ▸ hz
      · exact hw.1 b e
    · rw [List.sum_cons,hw.2,show mult z (n+1)=mult z n+z from rfl]; omega
    · intro b hb
      exact (List.mem_cons.mp hb).elim id (l b)

theorem multValue (z : Int) (n : Nat) : mult z n = (n : Int)*z := by
  induction n with
  | zero => simp [mult,line]
  | succ n ih =>
    rw [show mult z (n+1) = mult z n + z from rfl,ih]
    simp [Int.add_mul]

theorem criticalExists {z y} (hz : S.Atom z) (hy : S.Atom y) (d : y≠z) :
    ∃ n, S.Critical z n := by
  apply least _ y.toNat
  obtain ⟨w,hw,l⟩ := S.repeatWord y z.toNat hy
  have a := hz.2.1
  have b := hy.2.1
  have e : mult z y.toNat = mult y z.toNat := by
    rw [multValue,multValue,show (y.toNat : Int)=y by omega,
      show (z.toNat : Int)=z by omega,Int.mul_comm]
  exact ⟨by omega,w,by rw [e]; exact hw, fun t => d (l z t).symm⟩

theorem criticalUnique {z} {n m : Nat} (a : S.Critical z n)
    (b : S.Critical z m) : n=m := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_lt (fun h => a.2 m h b.1)
  · exact Nat.le_of_not_lt (fun h => b.2 n h a.1)

def Single (v z : Int) := ∀ b, S.Atom b → S.Uses v b → b=z

theorem shortSingle {z : Int} {n m : Nat} (c : S.Critical z n)
    (l : m < n) : S.Single (mult z m) z := by
  induction m with
  | zero =>
    intro b hb u
    have p := S.pos (show S.mem (0-b) from u)
    have := hb.2.1
    omega
  | succ m ih =>
    intro b hb u
    apply Classical.byContradiction
    intro d
    unfold Uses at u
    obtain ⟨w,hw⟩ := S.factor u
    have nz : z ∉ w := by
      intro e
      obtain ⟨v,t,eq⟩ := List.mem_iff_append.mp e
      subst w
      have sr := S.sumMem (v ++ t) (by
        intro i hi
        apply hw.1
        simp only [List.mem_append,List.mem_cons] at hi ⊢
        exact hi.imp_right Or.inr)
      have val := hw.2
      rw [sumAppend,List.sum_cons,show mult z (m+1)=mult z m+z from rfl] at val
      rw [sumAppend] at sr
      exact d (ih (by omega) b hb (by
        unfold Uses
        rw [show mult z m-b=v.sum+t.sum by omega]
        exact sr))
    apply c.2 (m+1) l
    refine ⟨by omega,b::w,⟨?_,?_⟩,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with e|e
      · exact e.symm ▸ hb
      · exact hw.1 t e
    · rw [List.sum_cons,hw.2]; omega
    · simp [Ne.symm d,nz]
end P20.NS
namespace P20.NS
variable (S : NS)
theorem onlyMult {v z} (h : S.mem v) (s : S.Single v z) :
    ∃ n, v=mult z n := by
  obtain ⟨w,hw,e⟩ := S.factor h
  subst v
  clear h
  induction w with
  | nil => exact ⟨0,rfl⟩
  | cons b w ih =>
    have tailAtoms : ∀ a ∈ w, S.Atom a := fun a ha => hw a (by simp [ha])
    have hb := hw b (by simp)
    rw [List.sum_cons] at s ⊢
    have e := s b hb (by
      unfold Uses
      rw [show b+w.sum-b=w.sum by omega]
      exact S.sumMem w tailAtoms)
    have t : S.Single w.sum z := by
      intro a ha u
      apply s a ha
      unfold Uses at *
      rw [show b+w.sum-a=b+(w.sum-a) by omega]
      exact S.add hb.1 u
    obtain ⟨n,l⟩ := ih tailAtoms t
    exact ⟨n+1,by rw [show mult z (n+1)=mult z n+z from rfl]; omega⟩

theorem pfPositive {p} (hp : S.PF p) : 0 < p := by
  have h := S.excludes hp S.lastPF
  by_cases a : p < 0
  · exact (h (by have := S.positive; omega) (S.tail (by omega))).elim
  have b : p ≠ 0 := fun e => hp.1 (e.symm ▸ S.zero)
  omega

theorem singleReturn {p h z} (hp : S.PF p) (ha : S.Atom h) (hz : S.Atom z) :
    S.Single (p+h) z ↔ ∃ m, S.Critical z (m+1) ∧ p+h=mult z m := by
  constructor
  · intro s
    obtain ⟨m,e⟩ := S.onlyMult (hp.2 h ha.1 ha.2.1) s
    have d : z ≠ h := by
      intro eq
      subst h
      have pp := S.pfPositive hp
      have pz := hz.2.1
      cases m with
      | zero => change p+z=0 at e; omega
      | succ m =>
        rw [show mult z (m+1)=mult z m+z from rfl] at e
        exact hp.1 (by rw [show p=mult z m by omega]; exact S.mult_mem hz.1 m)
    refine ⟨m,?_,e⟩
    constructor
    · obtain ⟨w,hw⟩ := S.factor (hp.2 z hz.1 hz.2.1)
      have nz : z ∉ w := by
        intro l
        have u := (S.fullSupport (v:=p+z) hz).mpr ⟨w,hw,l⟩
        unfold Uses at u
        rw [show p+z-z=p by omega] at u
        exact hp.1 u
      refine ⟨by omega,h::w,⟨?_,?_⟩,by simp [d,nz]⟩
      · intro b hb
        rcases List.mem_cons.mp hb with eq|eq
        · exact eq.symm ▸ ha
        · exact hw.1 b eq
      · rw [List.sum_cons,hw.2,show mult z (m+1)=mult z m+z from rfl]
        omega
    · rintro n l ⟨pos,w,hw,nz⟩
      have gt := grows 0 z hz.2.1 n
      change 0+(n:Int) ≤ mult z n at gt
      cases w with
      | nil => have eq := hw.2; change (0:Int)=mult z n at eq; omega
      | cons b w =>
        have hb := hw.1 b (by simp)
        have eq := hw.2
        rw [List.sum_cons] at eq
        have r := S.sumMem w (fun a h => hw.1 a (by simp [h]))
        have t := S.add r (S.diffMult hz.1 (show n ≤ m by omega))
        have bz := s b hb (by
          unfold Uses
          rw [show p+h-b=w.sum+(mult z m-mult z n) by omega]
          exact t)
        exact nz (by simp [bz])
  · rintro ⟨m,c,e⟩
    rw [e]
    exact S.shortSingle c (by omega)
end P20.NS
#print axioms P20.NS.lastPF
#print axioms P20.NS.upper
#print axioms P20.NS.excludes
#print axioms P20.NS.reflect
#print axioms P20.NS.partition
#print axioms P20.NS.reflection
#print axioms P20.NS.asNG
#print axioms P20.NS.least
#print axioms P20.NS.grows
#print axioms P20.NS.boundary
#print axioms P20.NS.uniform
#print axioms P20.NS.sumAppend
#print axioms P20.NS.factorNat
#print axioms P20.NS.factor
#print axioms P20.NS.sumMem
#print axioms P20.NS.fullSupport
#print axioms P20.NS.pfAtoms
#print axioms P20.NS.transfer
#print axioms P20.NS.opposite
#print axioms P20.NS.mult_mem
#print axioms P20.NS.mult_split
#print axioms P20.NS.proper
#print axioms P20.NS.mixed
#print axioms P20.NS.cancel
#print axioms P20.NS.occurs
#print axioms P20.NS.outside_next
#print axioms P20.NS.lastIndex
#print axioms P20.reduction
#print axioms P20.weightLimit
#print axioms P20.weightEnd
#print axioms P20.NS.apDecomposition
#print axioms P20.NS.maxApPF
#print axioms P20.NS.subLength
#print axioms P20.NS.coverBound
#print axioms P20.NS.boundFour
#print axioms P20.NS.diffMult
#print axioms P20.NS.apWord
#print axioms P20.NS.boxes
#print axioms P20.NS.repeatWord
#print axioms P20.NS.multValue
#print axioms P20.NS.criticalExists
#print axioms P20.NS.criticalUnique
#print axioms P20.NS.shortSingle
#print axioms P20.NS.onlyMult
#print axioms P20.NS.pfPositive
#print axioms P20.NS.singleReturn
