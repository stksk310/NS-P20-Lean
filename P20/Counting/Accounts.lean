module

public import P20.Counting.Mass

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p z : Int}

def seen (g : List Int) (p : Int) := num g (S.Counted p)
def solo (l g : List Int) (p : Int) :=
  num g (fun z => S.Counted p z ∧ S.degree l z=1)
def stamps (l g : List Int) (p : Int) :=
  num g (fun z => S.Counted p z ∧ S.degree l z=1 ∧ ¬ S.CenterAt z)
def Thin (l g : List Int) (p : Int) := S.seen g p=2 ∧ S.stamps l g p=1
def loss (l g : List Int) (p : Int) := max 0 (4*bit (S.Low p)-S.budget l g p)
def gain (l g : List Int) (p : Int) := max 0 (S.budget l g p-4*bit (S.Low p))

theorem budgetSplit (l g : List Int) (p : Int) :
    S.budget l g p=S.seen g p+S.solo l g p := by
  unfold budget seen solo num
  rw [← totAdd]
  apply totEq
  intro z _
  by_cases c : S.Counted p z <;> by_cases b : S.degree l z=1 <;> simp [share,bit,c,b]

theorem stampsLe (l g : List Int) (p : Int) : S.stamps l g p≤S.solo l g p :=
  numMono (fun _ _ t => ⟨t.1,t.2.1⟩)

theorem totals (a : S.AS) (h : S.Complete l) (cap : ∀ z∈g, S.degree l z≤2) :
    4*num l S.Low+2*num g (S.mark l)+tot l (S.gain l g) =
    2*num g S.FullAt+tot l (S.loss l g) := by
  have w := S.shareSum a h cap
  have e := totEq (l:=l) (w:=fun p => 4*bit (S.Low p)+S.gain l g p)
    (v:=fun p => S.budget l g p+S.loss l g p) (by
      intro p _
      simp only [gain,loss]; omega)
  rw [totAdd,totMul,totAdd] at e
  unfold num at *
  omega

theorem totalLower {v : Int → Int} (_nd : l.Nodup) (hp : p∈l)
    (nn : ∀ z, 0≤v z) : v p≤tot l v := by
  rw [totPerm (List.perm_cons_erase hp),totCons]
  have h := totLe (l:=l.erase p) (w:=fun _ => 0) (v:=v) (fun z _ => nn z)
  rw [totConst,Int.zero_mul] at h
  omega

structure Local (l g : List Int) : Prop where
  cap : ∀ z∈g, S.degree l z+bit (S.CenterAt z)≤2
  marks : num l S.Mid≤num g (S.mark l)
  twice : ∀ p∈l, S.Low p → 2≤S.seen g p
  stamp : ∀ p∈l, S.Low p → 1≤S.stamps l g p
  nn : ∀ p∈l, ∀ q∈l, S.Low p → S.Low q → S.Thin l g p → S.Thin l g q →
    S.budget l g p<4 → S.budget l g q<4 → p=q
  mn : l.length=5 → num g (S.mark l)=1 → S.edge l → ∀ p∈l, S.Low p → ¬ S.Thin l g p

theorem debit (t : S.Local l g) (hp : p∈l) :
    S.loss l g p≤bit (S.Low p ∧ S.Thin l g p ∧ S.budget l g p<4) := by
  have eq := S.budgetSplit l g p
  have le := S.stampsLe l g p
  unfold loss
  by_cases b : S.Low p
  · have h := t.stamp p hp b
    have j := t.twice p hp b
    rw [hit b]
    by_cases k : S.budget l g p<4
    · have m : S.Thin l g p := by unfold Thin; omega
      rw [hit ⟨b,m,k⟩]; omega
    have := (bitBounds (S.Low p ∧ S.Thin l g p ∧ S.budget l g p<4)).1
    omega
  have q : 0≤S.seen g p := (numBounds _ _).1
  have r : 0≤S.solo l g p := (numBounds _ _).1
  have := (bitBounds (S.Low p ∧ S.Thin l g p ∧ S.budget l g p<4)).1
  rw [miss b]; omega

theorem lossLimit (hl : S.Complete l) (t : S.Local l g) :
    tot l (S.loss l g)≤1 ∧ (l.length=5 → num g (S.mark l)=1 → S.edge l → tot l (S.loss l g)≤0) := by
  let w := fun p => S.Low p ∧ S.Thin l g p ∧ S.budget l g p<4
  have b : tot l (S.loss l g)≤num l w := totLe (fun p hp => S.debit t hp)
  constructor
  · have e : num l w≤1 := numOne hl.1 (fun p hp q hq a c =>
      t.nn p hp q hq a.1 c.1 a.2.1 c.2.1 a.2.2 c.2.2)
    omega
  intro n mark i
  have e : num l w=0 := numZero (fun p hp a => t.mn n mark i p hp a.1 a.2.1)
  omega

theorem neighbor (hl : S.Complete l) (atoms : ∀ z, z∈g ↔ S.Atom z) (nd : g.Nodup)
    (t : S.Local l g) (len : l.length=5) (mark : num g (S.mark l)=1) (inc : S.edge l) : 0<tot l (S.gain l g) := by
  obtain ⟨z,hz,mid,pos⟩ := inc
  obtain ⟨p,hp,c⟩ := (numPos (w:=fun p => S.Counted p z) hl.1).mp pos
  have m := (atoms z).mpr hz
  have cap := t.cap z m
  rw [hit mid] at cap
  have one : S.degree l z=1 := by omega
  have s : S.stamps l g p+1 ≤ S.solo l g p := by
    unfold stamps solo num
    rw [totPerm (List.perm_cons_erase m),totPerm (List.perm_cons_erase m),totCons,totCons]
    rw [hit (show S.Counted p z ∧ S.degree l z=1 from ⟨c,one⟩),
      miss (show ¬ (S.Counted p z ∧ S.degree l z=1 ∧ ¬ S.CenterAt z) from fun u => u.2.2 mid)]
    have w := S.stampsLe l (g.erase z) p
    unfold stamps solo num at w
    omega
  have low := c.1
  have u := t.stamp p hp low
  have v := t.twice p hp low
  have no := t.mn len mark ⟨z,hz,mid,pos⟩ p hp low
  unfold Thin at no
  have eq := S.budgetSplit l g p
  have r := totalLower (v:=S.gain l g) hl.1 hp (by intro y; unfold gain; omega)
  have positive : 0<S.gain l g p := by unfold gain; rw [hit low]; omega
  omega
end
end P20.NS
