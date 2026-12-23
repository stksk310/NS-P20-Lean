module

public import P20.Midpoint.Isolated

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
def bit (p : Prop) : Int := if p then 1 else 0
theorem hit {p} (h : p) : bit p=1 := if_pos h
theorem miss {p} (h : ¬p) : bit p=0 := if_neg h
theorem bitBounds (p) : 0≤bit p ∧ bit p≤1 := by
  unfold bit; split <;> omega

def tot (l : List Int) (w : Int → Int) := (l.map w).sum
variable {l d : List Int} {w v : Int → Int}
@[simp] theorem totNil (w) : tot [] w=0 := rfl
@[simp] theorem totCons (a l w) : tot (a::l) w=w a+tot l w := List.sum_cons

theorem totLe (le : ∀ p ∈ l, w p ≤ v p) : tot l w ≤ tot l v := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a l ih =>
    simp only [totCons]
    exact Int.add_le_add (le a (by simp)) (ih (fun p h => le p (by simp [h])))

theorem totEq (eq : ∀ p ∈ l, w p = v p) : tot l w = tot l v :=
  Int.le_antisymm (totLe (fun p h => by rw [eq p h]; exact Int.le_refl _))
    (totLe (fun p h => by rw [eq p h]; exact Int.le_refl _))

theorem totConst (l : List Int) (c : Int) : tot l (fun _ => c)=c*l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [totCons,ih,List.length_cons,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]; omega

theorem totAdd (l : List Int) (w v) :
    tot l (fun p => w p+v p)=tot l w+tot l v := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [totCons,ih]; omega

theorem totSub (l : List Int) (w v) :
    tot l (fun p => w p-v p)=tot l w-tot l v := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [totCons,ih]; omega

theorem totMul (l : List Int) (c : Int) (w) :
    tot l (fun p => c*w p)=c*tot l w := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [totCons,ih,Int.mul_add]

theorem totSwap (l d : List Int) (w : Int → Int → Int) :
    tot l (fun p => tot d (w p))=tot d (fun h => tot l (fun p => w p h)) := by
  induction l with
  | nil => simp [totConst]
  | cons a l ih => simp only [totCons,ih,totAdd]

theorem totPerm (e : l.Perm d) (w) : tot l w=tot d w := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp only [totCons,ih]
  | swap => simp only [totCons]; omega
  | trans _ _ ih ik => exact ih.trans ik

theorem totBijection (nd : l.Nodup) (dd : d.Nodup)
    (t : Int → Int) (inj : ∀ x y, t x=t y → x=y)
    (e : ∀ y, y∈d ↔ ∃ x ∈ l, t x=y) (w) : tot l (fun x => w (t x))=tot d w := by
  induction l generalizing d with
  | nil =>
    cases d with
    | nil => rfl
    | cons a d => obtain ⟨x,h,_⟩ := (e a).mp (by simp); simp at h
  | cons a l ih =>
    have tmem := (e (t a)).mpr ⟨a,by simp,rfl⟩
    rw [totPerm (List.perm_cons_erase tmem) w,totCons,totCons]
    congr 1
    have h := List.nodup_cons.mp nd
    apply ih h.2 (List.Nodup.erase _ dd)
    intro y
    constructor
    · intro b
      obtain ⟨x,hx,rfl⟩ := (e y).mp (List.mem_of_mem_erase b)
      exact ⟨x,(List.mem_cons.mp hx).resolve_left (fun u => dd.not_mem_erase (u ▸ b)),rfl⟩
    · rintro ⟨x,hx,rfl⟩
      have k : t x≠t a := fun z => h.1 (inj _ _ z ▸ hx)
      exact (List.mem_erase_of_ne k).mpr ((e _).mpr ⟨_,by simp [hx],rfl⟩)

def num (l : List Int) (q : Int → Prop) := tot l (fun p => bit (q p))
theorem numBounds (l : List Int) (q) : 0≤num l q ∧ num l q ≤ l.length := by
  have a := totLe (l:=l) (w:=fun _ => 0) (v:=fun p => bit (q p)) (fun x _ => (bitBounds _).1)
  have b := totLe (l:=l) (v:=fun _ => 1) (w:=fun p => bit (q p)) (fun x _ => (bitBounds _).2)
  rw [totConst,Int.zero_mul] at a
  rw [totConst,Int.one_mul] at b
  exact ⟨a,b⟩

theorem numExact {q : Int → Prop} (nd : l.Nodup) (e : ∀ z, z∈d ↔ z∈l ∧ q z)
    (dd : d.Nodup) : num l q=d.length := by
  induction d generalizing l with
  | nil =>
    have t : ∀ z ∈ l, bit (q z)=0 := fun z h => miss (fun v => by have := (e z).mpr ⟨h,v⟩; simp at this)
    unfold num
    rw [totEq (v:=fun _ => 0) t,totConst]; simp
  | cons a d ih =>
    obtain ⟨b,c⟩ := (e a).mp (by simp)
    have h := List.nodup_cons.mp dd
    have j : ∀ z, z∈d ↔ z∈l.erase a ∧ q z := by
      intro z
      by_cases t : z=a
      · subst z; simp [h.1,nd.not_mem_erase]
      simpa [t,List.mem_erase_of_ne t] using e z
    have tt := ih (List.Nodup.erase a nd) j h.2
    unfold num at *
    rw [totPerm (List.perm_cons_erase b),totCons,hit c,tt,List.length_cons]
    omega

theorem selectNum (nd : l.Nodup) (q : Int → Prop) :
    ∃ d : List Int, d.Nodup ∧ (∀ z, z∈d ↔ z∈l ∧ q z) ∧ num l q=d.length := by
  induction l with
  | nil => exact ⟨[],by simp,by simp,rfl⟩
  | cons a l ih =>
    obtain ⟨u,r⟩ := List.nodup_cons.mp nd
    obtain ⟨d,hd,e,_⟩ := ih r
    by_cases c : q a
    · have eq : ∀ z, z∈a::d ↔ z∈a::l ∧ q z := by
        intro z
        by_cases t : z=a
        · subst z; simp [c]
        simp [t,e]
      have n := List.nodup_cons.mpr ⟨fun z => u ((e a).mp z).1,hd⟩
      exact ⟨a::d,n,eq,numExact nd eq n⟩
    have eq : ∀ z, z∈d ↔ z∈a::l ∧ q z := by
      intro z
      by_cases t : z=a
      · subst z; simp [c,e]
      simp [t,e]
    exact ⟨d,hd,eq,numExact nd eq hd⟩
theorem numMono {q r : Int → Prop} (e : ∀ p ∈ l, q p → r p) : num l q ≤ num l r := by
  apply totLe
  intro p hp
  by_cases t : q p
  · rw [hit t,hit (e p hp t)]; omega
  rw [miss t]; exact (bitBounds _).1

theorem numZero {q : Int → Prop} (e : ∀ p ∈ l, ¬q p) : num l q=0 := by
  unfold num
  rw [totEq (v:=fun _ => 0) (fun p h => miss (e p h)),totConst,Int.zero_mul]

theorem numUnique {q : Int → Prop} (nd : l.Nodup)
    (le : num l q≤1) {a b} (ha : a∈l) (hb : b∈l) (qa : q a) (qb : q b) : a=b := by
  obtain ⟨v,_,e,en⟩ := selectNum nd q
  have u := (e a).mpr ⟨ha,qa⟩
  have w := (e b).mpr ⟨hb,qb⟩
  match v with
  | [] => simp at u
  | [_] => simp at u w; exact u.trans w.symm
  | _::_::_ => simp only [List.length_cons] at en; omega

theorem numAtMost {q : Int → Prop} (nd : l.Nodup) (v : List Int)
    (e : ∀ z∈l, q z → z∈v) : num l q ≤ v.length := by
  obtain ⟨d,dn,E,len⟩ := selectNum nd q
  have t := subLength d v dn (fun z m => e z ((E z).mp m).1 ((E z).mp m).2)
  omega

theorem numOne {q : Int → Prop} (nd : l.Nodup) (e : ∀ z∈l, ∀ w∈l, q z → q w → z=w) :
    num l q≤1 := by
  obtain ⟨d,dn,E,len⟩ := selectNum nd q
  match d with
  | [] | [_] => simp at len; omega
  | a::b::t =>
    obtain ⟨ha,qa⟩ := (E a).mp (by simp)
    obtain ⟨hb,qb⟩ := (E b).mp (by simp)
    exact ((List.nodup_cons.mp dn).1 (by simp [e a ha b hb qa qb])).elim

theorem numTwo {q : Int → Prop} (nd : l.Nodup) (h : 1<num l q) :
    ∃ z w, z∈l ∧ w∈l ∧ q z ∧ q w ∧ z≠w := by
  apply Classical.byContradiction
  intro no
  apply Int.not_le_of_gt h
  exact numOne nd (fun z hz w hw qa qb =>
    Classical.byContradiction (fun d => no ⟨z,w,hz,hw,qa,qb,d⟩))

theorem intList (n : Nat) :
    ∃ l : List Int, l.Nodup ∧ ∀ p, p∈l ↔ 0≤p ∧ p<(n:Int) := by
  induction n with
  | zero => exact ⟨[],by simp,by intro p; simp⟩
  | succ n ih =>
    obtain ⟨l,nd,e⟩ := ih
    refine ⟨(n:Int)::l,List.nodup_cons.mpr ⟨by rw [e]; omega,nd⟩,?_⟩
    intro p
    rw [List.mem_cons,e]; omega

variable (S : NS)
def Complete (l : List Int) := l.Nodup ∧ ∀ p, p∈l ↔ S.P p

theorem pfList : ∃ l, S.Complete l := by
  obtain ⟨u,nu,e⟩ := intList S.F.toNat
  obtain ⟨l,nl,E,_⟩ := selectNum nu S.P
  refine ⟨l,nl,?_⟩
  intro p
  rw [E,e,Int.toNat_of_nonneg (by have := S.positive; omega)]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have a := S.pfPositive h.1
  have v := S.upper h.1
  have t := h.2
  omega

theorem reflectedSum (hl : S.Complete l) (asym : S.AS) (w : Int → Int) :
    tot l (fun p => w (S.F-p))=tot l w := by
  apply totBijection hl.1 hl.1 _ (fun _ _ h => by omega)
  intro y
  constructor
  · intro h
    exact ⟨S.F-y,(hl.2 _).mpr (S.reflect asym ((hl.2 _).mp h)),by omega⟩
  · rintro ⟨p,h,rfl⟩
    exact (hl.2 _).mpr (S.reflect asym ((hl.2 _).mp h))

def occ (d : List Int) (v : Int) := num d (S.Uses v)
def inp (d : List Int) (v : Int) := num d (fun h => S.P (v-h))
def score (d : List Int) (v : Int) := 5-2*S.occ d v-S.inp d v
def volume (l d : List Int) (t : Int → Int) := tot l (fun p => tot d (fun h => t (p+h)))

theorem pointMass (asym : S.AS) (p h z : Int) :
    bit (S.Uses (p+h) z) + bit (S.Uses (S.F-p+z) h) + bit (S.P (p+h-z)) = 1 := by
  unfold Uses
  rw [show S.F-p+z-h=S.F-(p+h-z) by omega]
  rcases S.partition asym (p+h-z) with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · rw [hit a,miss b,miss c]; rfl
  · rw [miss a,hit b,miss c]; rfl
  · rw [miss a,miss b,hit c]; rfl
theorem pointSum (asym : S.AS) (d : List Int) (p : Int) :
    tot d (fun h => S.occ d (p+h)) + tot d (fun h => S.occ d (S.F-p+h)) +
    tot d (fun h => S.inp d (p+h)) = (d.length:Int)*d.length := by
  have e (h : Int) : S.occ d (p+h) + tot d (fun z => bit (S.Uses (S.F-p+z) h)) +
      S.inp d (p+h) = d.length := by
    have v := totEq (l:=d) (w:=fun z => bit (S.Uses (p+h) z) +
      bit (S.Uses (S.F-p+z) h) + bit (S.P (p+h-z))) (v:=fun _ => 1)
      (fun z _ => S.pointMass asym p h z)
    rw [totAdd,totAdd,totConst,Int.one_mul] at v
    exact v
  have t := totEq (l:=d) (fun h _ => e h)
  rw [totAdd,totAdd,totConst,totSwap d d (fun h z => bit (S.Uses (S.F-p+z) h))] at t
  exact t

/-- Delete one atom first. Only the four remaining inputs and targets are summed. -/
theorem fourMass (asym : S.AS) (hl : S.Complete l) (hd : d.length=4) :
    volume l d (S.score d) = 4*(l.length:Int) := by
  have t := totEq (l:=l) (fun p _ => S.pointSum asym d p)
  rw [totAdd,totAdd,totConst,hd,S.reflectedSum hl asym (fun p => tot d (fun h => S.occ d (p+h)))] at t
  unfold volume score
  simp only [totSub,totMul,totConst,hd] at *
  omega

theorem volumeLe {a b : Int → Int} (h : ∀ p ∈ l, ∀ z ∈ d, a (p+z)≤b (p+z)) :
    volume l d a ≤ volume l d b := totLe fun p hp => totLe fun z hz => h p hp z hz

theorem volumeAdd (l d : List Int) (a b) :
    volume l d (fun v => a v+b v)=volume l d a+volume l d b := by
  simp only [volume,totAdd]

theorem volumeMul (l d : List Int) (c : Int) (a) :
    volume l d (fun v => c*a v)=c*volume l d a := by
  simp only [volume,totMul]

theorem pointIndicator (nd : l.Nodup) (x : Int) :
    num l (fun p => p=x) = bit (x∈l) := by
  by_cases h : x∈l
  · have t : ∀ z, z∈[x] ↔ z∈l ∧ z=x := by
      intro z
      by_cases b : z=x
      · subst z; simp [h]
      simp [b]
    rw [hit h,numExact nd t (by simp)]
    rfl
  rw [miss h,numZero (l:=l) (q:=fun p => p=x) (fun p b e => h (e ▸ b))]

theorem atDegree (hl : S.Complete l) (d : List Int) (x : Int) :
    volume l d (fun v => bit (v=x))=S.inp d x := by
  unfold volume inp num
  rw [totSwap l d (fun p h => bit (p+h=x))]
  apply totEq
  intro h _
  have e : (fun p => bit (p+h=x))=(fun p => bit (p=x-h)) := by
    funext p
    rw [show p+h=x ↔ p=x-h by omega]
  change _=bit (S.P (x-h))
  rw [e,← hl.2]
  exact pointIndicator hl.1 _

end
end P20.NS
