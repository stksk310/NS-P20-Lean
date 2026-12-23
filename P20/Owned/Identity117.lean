module

public import P20.Owned.Rigid117

@[expose] public section

namespace P20.NS
noncomputable section
open Classical
variable (S : NS) {l g : List Int} {p q i j z : Int}

/-- Slack of the reflection inequality opp113 summed over the orbit. -/
def slack117 (g : List Int) (p : Int) :=
  if p=S.F-p then 20-S.total113 g p else 40-S.total113 g p-S.total113 g (S.F-p)

/-- A row in a column holding only its own colour has value at most two plus the number of
    complementary partners in that column. -/
theorem exclusiveVal117 (t : S.LargeAS l g) (e : S.Entry p i z)
    (ex : ∀ q j, S.Entry q j z → q=p ∨ q=S.F-p) :
    S.val113 g p i ≤ 2 + num g (fun j => S.Entry (S.F-p) j z ∧ j≠i) := by
  unfold val113 num
  have b : tot g (fun j => 2*bit (j=z)) ≤ 2 := by
    rw [totMul]
    have pz := pointIndicator t.nd z
    unfold num at pz
    rw [pz]
    have := bitBounds (z∈g)
    omega
  have c := totLe (l:=g) (w:=S.weight113 p i)
    (v:=fun j => 2*bit (j=z) + bit (S.Entry (S.F-p) j z ∧ j≠i)) (by
    intro j mj
    have hj := (t.atoms j).mp mj
    dsimp only [weight113]
    have := bitBounds (j=z)
    have := bitBounds (S.Entry (S.F-p) j z ∧ j≠i)
    by_cases h : S.pureReturn p i ∧ i≠j ∧ S.P (p+i-j)
    · obtain ⟨pr,ne,hq⟩ := h
      have e' : S.Entry (p+i-j) j z :=
        ⟨hq,hj,by rw [show p+i-j+j=p+i by omega]; exact e.2.2⟩
      have o : p+i-j=S.F-p := by
        rcases ex _ _ e' with o|o
        · exact absurd (by omega : i=j) ne
        · exact o
      have f : S.Entry (S.F-p) j z ∧ j≠i := ⟨by rw [← o]; exact e',Ne.symm ne⟩
      have nu : ¬ S.Uses (p+i) j := by
        unfold Uses
        exact hq.1.1
      rw [miss nu,hit ⟨pr,ne,hq⟩,
        miss (show ¬ (S.pureReturn p i ∧ i≠j ∧ S.P (p+i-j) ∧ p+i-j≠S.F-p) from
          fun k => k.2.2.2 o),hit f]
      omega
    rw [miss h,miss (show ¬ (S.pureReturn p i ∧ i≠j ∧ S.P (p+i-j) ∧ p+i-j≠S.F-p) from
      fun k => h ⟨k.1,k.2.1,k.2.2.1⟩)]
    by_cases w : S.Uses (p+i) j
    · rw [hit w,hit (e.2.2 j hj w)]
      omega
    rw [miss w]
    omega)
  rw [totAdd] at c
  show _ ≤ 2 + tot g (fun j => bit (S.Entry (S.F-p) j z ∧ j≠i))
  omega

theorem entryOne117 (t : S.LargeAS l g) (hz : S.Atom z) (r : Int) :
    num g (fun j => S.Entry r j z) ≤ 1 := by
  apply numOne t.nd
  intro a _ b _ ea eb
  have := S.sameColumn hz ea eb
  omega

theorem debtNonneg117 (g : List Int) (p i : Int) : 0 ≤ S.debt113 g p i := by
  unfold debt113
  exact Int.le_max_left _ _

theorem paidNonneg117 (g : List Int) (p z : Int) : 0 ≤ S.paid113 g p z := by
  unfold paid113
  have := totLe (l:=g) (w:=fun _ => (0:Int))
    (v:=fun i => S.debt113 g p i * bit (S.Entry p i z)) (by
      intro i _
      have := S.debtNonneg117 g p i
      have := bitBounds (S.Entry p i z)
      exact Int.mul_nonneg (by omega) (by omega))
  rw [totConst] at this
  omega

theorem paidEq117 (t : S.LargeAS l g) (hz : S.Atom z) (mi : i∈g) (e : S.Entry p i z) :
    S.paid113 g p z = S.debt113 g p i := by
  unfold paid113
  rw [totPerm (List.perm_cons_erase mi),totCons,hit e,Int.mul_one]
  have a := totEq (l:=g.erase i) (w:=fun j => S.debt113 g p j*bit (S.Entry p j z))
    (v:=fun _ => 0) (by
      intro j mj
      have ne := ((List.Nodup.mem_erase_iff t.nd).mp mj).1
      have no : ¬ S.Entry p j z := fun w => by have := S.sameColumn hz e w;omega
      simp only [miss no,Int.mul_zero])
  rw [a,totConst,Int.zero_mul,Int.add_zero]

/-- The debt of a row in a column holding only its colour. -/
theorem exclusiveDebt117 (t : S.LargeAS l g) (e : S.Entry p i z)
    (ex : ∀ q j, S.Entry q j z → q=p ∨ q=S.F-p) :
    2 - num g (fun j => S.Entry (S.F-p) j z ∧ j≠i) ≤ S.debt113 g p i := by
  have := S.exclusiveVal117 t e ex
  unfold debt113
  omega

theorem flipEx117 (ex : ∀ q j, S.Entry q j z → q=p ∨ q=S.F-p) :
    ∀ q j, S.Entry q j z → q=S.F-p ∨ q=S.F-(S.F-p) := by
  intro q j f
  rw [show S.F-(S.F-p)=p by omega]
  exact (ex q j f).symm

/-- An exclusive column carries debt at least two over the orbit. -/
theorem columnDebt117 (t : S.LargeAS l g) (x : S.exclusive113 p z) :
    2 ≤ S.paid113 g p z + (if p=S.F-p then 0 else S.paid113 g (S.F-p) z) := by
  obtain ⟨hz,⟨r,k,o,ek⟩,ex⟩ := x
  have ex' := S.flipEx117 ex
  have pp := S.paidNonneg117 g p z
  have pq := S.paidNonneg117 g (S.F-p) z
  by_cases mid : p=S.F-p
  · rw [if_pos mid]
    have ek' : S.Entry p k z := by
      rcases o with o|o
      · rw [o] at ek; exact ek
      · rw [o,← mid] at ek; exact ek
    have mk := (t.atoms k).mpr ek'.2.1
    have d := S.exclusiveDebt117 t ek' ex
    have z0 : num g (fun j => S.Entry (S.F-p) j z ∧ j≠k) = 0 := by
      apply numZero
      intro j _ ⟨f,ne⟩
      rw [← mid] at f
      have := S.sameColumn hz ek' f
      omega
    rw [S.paidEq117 t hz mk ek']
    omega
  rw [if_neg mid]
  by_cases a : ∃ i∈g, S.Entry p i z
  · obtain ⟨i,mi,ei⟩ := a
    have d := S.exclusiveDebt117 t ei ex
    have n1 := numMono (l:=g) (q:=fun j => S.Entry (S.F-p) j z ∧ j≠i)
      (r:=fun j => S.Entry (S.F-p) j z) (fun _ _ h => h.1)
    have n2 := S.entryOne117 t hz (S.F-p)
    rw [S.paidEq117 t hz mi ei]
    by_cases b : ∃ j∈g, S.Entry (S.F-p) j z
    · obtain ⟨j,mj,ej⟩ := b
      have d' := S.exclusiveDebt117 t ej ex'
      have m1 := numMono (l:=g) (q:=fun k => S.Entry (S.F-(S.F-p)) k z ∧ k≠j)
        (r:=fun k => S.Entry (S.F-(S.F-p)) k z) (fun _ _ h => h.1)
      have m2 := S.entryOne117 t hz (S.F-(S.F-p))
      rw [S.paidEq117 t hz mj ej]
      omega
    have z0 : num g (fun j => S.Entry (S.F-p) j z ∧ j≠i) = 0 :=
      numZero (fun j mj h => b ⟨j,mj,h.1⟩)
    omega
  rcases o with o|o
  · rw [o] at ek
    exact absurd ⟨k,(t.atoms k).mpr ek.2.1,ek⟩ a
  rw [o] at ek
  have mk := (t.atoms k).mpr ek.2.1
  have d := S.exclusiveDebt117 t ek ex'
  have z0 : num g (fun j => S.Entry (S.F-(S.F-p)) j z ∧ j≠k) = 0 := by
    apply numZero
    intro j mj h
    rw [show S.F-(S.F-p)=p by omega] at h
    exact a ⟨j,mj,h.1⟩
  rw [S.paidEq117 t hz mk ek]
  omega

/-- Each row sits in at most one column, so the column debts do not exceed the row debts. -/
theorem paidRow117 (t : S.LargeAS l g) (hp : S.P p) :
    tot g (S.paid113 g p) ≤ S.deficit113 g p := by
  unfold paid113 deficit113
  rw [totSwap g g (fun z i => S.debt113 g p i * bit (S.Entry p i z))]
  apply totLe
  intro i mi
  rw [totMul]
  have one : num g (fun z => S.Entry p i z) ≤ 1 := by
    apply numOne t.nd
    intro a ma b mb ea eb
    have ha := (t.atoms a).mp ma
    have hb := (t.atoms b).mp mb
    exact (ea.2.2 b hb (S.atSingle hp.1 eb.2.1 eb.2.2)).symm
  have pos := numBounds g (fun z => S.Entry p i z)
  unfold num at one pos
  have := S.debtNonneg117 g p i
  have := Int.mul_le_mul_of_nonneg_left one this
  simpa using this

theorem orbitPaid117 (t : S.LargeAS l g) (hp : S.P p) :
    tot g (S.paid113 g p) + (if p=S.F-p then 0 else tot g (S.paid113 g (S.F-p)))
      ≤ 2*num g (S.exclusive113 p) := by
  have hq := S.reflect t.asym hp
  unfold num
  rw [←totMul]
  by_cases mid : p=S.F-p
  · rw [if_pos mid,Int.add_zero]
    apply totLe
    intro z mz
    have := bitBounds (S.exclusive113 p z)
    rcases S.paidOne113 t hp ((t.atoms _).mp mz) with no|⟨_,le,h,_⟩
    · omega
    simp only [hit h];omega
  rw [if_neg mid,←totAdd]
  apply totLe
  intro z mz
  try dsimp only
  have := bitBounds (S.exclusive113 p z)
  have hz := (t.atoms _).mp mz
  rcases S.paidOne113 t hp hz with no|⟨h0,le,h,i,e,u⟩
  · rcases S.paidOne113 t hq hz with no'|⟨_,le,h,_⟩
    · omega
    rw [hit (S.exFlip113.mp h)]
    omega
  rw [hit h]
  rcases S.paidOne113 t hq hz with no'|⟨h1,le',_,j,f,v⟩
  · omega
  have n : S.paid113 g p z≠2 := fun k => mid (u k _ _ f).symm
  have m : S.paid113 g (S.F-p) z≠2 := fun k => mid (v k _ _ e)
  omega

/-- Equality form of orbit113: the surplus of the orbit plus the slack of the reflection
    inequality is exactly twice the number of exclusive columns. -/
theorem identity117 (t : S.LargeAS l g) (nc : S.NoCross) (hp : S.P p) :
    S.surplus113 g p + (if p=S.F-p then 0 else S.surplus113 g (S.F-p)) + S.slack117 g p
      = 2*num g (S.exclusive113 p) ∧ 0 ≤ S.slack117 g p := by
  have hq := S.reflect t.asym hp
  have eq (r) : S.surplus113 g r - S.deficit113 g r = S.total113 g r - 20 := by
    have len : tot g (fun _ => 4)=20 := by rw [totConst,t.len];decide
    unfold surplus113 deficit113 total113
    rw [←len,←totSub,←totSub]
    apply totEq
    intro i _
    dsimp only [debt113,val113]
    omega
  have tb := S.totalBound113 t nc hp
  have b := S.payRow113 t hp
  have c := S.payRow113 t hq
  have b' := S.paidRow117 t hp
  have c' := S.paidRow117 t hq
  have ep := eq p
  have eq' := eq (S.F-p)
  have up := S.orbitPaid117 t hp
  have lo : 2*num g (S.exclusive113 p) ≤ tot g (S.paid113 g p) +
      (if p=S.F-p then 0 else tot g (S.paid113 g (S.F-p))) := by
    unfold num
    rw [←totMul]
    by_cases mid : p=S.F-p
    · rw [if_pos mid,Int.add_zero]
      apply totLe
      intro z _
      by_cases x : S.exclusive113 p z
      · have := S.columnDebt117 t x
        rw [if_pos mid] at this
        rw [hit x]
        omega
      rw [miss x]
      have := S.paidNonneg117 g p z
      omega
    rw [if_neg mid,←totAdd]
    apply totLe
    intro z _
    by_cases x : S.exclusive113 p z
    · have := S.columnDebt117 t x
      rw [if_neg mid] at this
      rw [hit x]
      omega
    rw [miss x]
    have := S.paidNonneg117 g p z
    have := S.paidNonneg117 g (S.F-p) z
    omega
  unfold slack117
  by_cases mid : p=S.F-p
  · rw [if_pos mid,if_pos mid] at *
    have e1 := congrArg (S.total113 g) mid
    omega
  rw [if_neg mid,if_neg mid] at *
  omega

/-- In the rigid case the reflection inequality is tight on the whole orbit. -/
theorem tight117 (t : S.LargeAS l g) (nc : S.NoCross) (hp : S.P p)
    (n : num g (S.exclusive113 p) = 0) : S.slack117 g p = 0 := by
  obtain ⟨e,s⟩ := S.identity117 t nc hp
  have a := S.surplusNonneg117 g p
  have b := S.surplusNonneg117 g (S.F-p)
  rw [n] at e
  by_cases mid : p=S.F-p
  · rw [if_pos mid] at e; omega
  rw [if_neg mid] at e; omega

end
end P20.NS
