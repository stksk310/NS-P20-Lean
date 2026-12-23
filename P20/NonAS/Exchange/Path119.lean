module

public import P20.NonAS.Exchange.Core119

@[expose] public section

namespace P20.NS
variable (S : NS) {r s t u v f h p q fr fs ft : Int}

/-! E10 §3.2 (unique path with three centre returns), for arbitrary atoms.
With full rows `r+f` and the level `s+f=t+h`, a return `p+s` in the two-leaf
monoid `⟨r,t⟩` cannot be mixed; each pure kind carries at most one PF label. -/

theorem natMul119 (hr : S.mem r) (x : Nat) : S.mem ((x:Int)*r) := by
  have := S.mult_mem hr x
  rwa [multValue] at this

theorem twoLeaf119 (hr : S.mem r) (ht : S.mem t) (x y : Nat) : S.mem ((x:Int)*r+(y:Int)*t) :=
  S.add (S.natMul119 hr x) (S.natMul119 ht y)

/-- A mixed centre return breaks the level `s+f=t+h`. -/
theorem centerPure119 (hr : S.Atom r) (ht : S.Atom t) (hh : S.PF h) (hp : S.PF p)
    (row : S.Admissible (r+f)) (lev : s+f=t+h) {x y : Nat}
    (e : p+s=(x:Int)*r+(y:Int)*t) (hx : 1≤x) (hy : 1≤y) : False := by
  have m := S.twoLeaf119 hr.1 ht.1 (x-1) (y-1)
  have w := S.add m (row p hp)
  apply hh.1
  apply S.via w
  have ex : ((x-1:Nat):Int)=(x:Int)-1 := by omega
  have ey : ((y-1:Nat):Int)=(y:Int)-1 := by omega
  rw [ex,ey]
  have : ((x:Int)-1)*r+((y:Int)-1)*t=(x:Int)*r+(y:Int)*t-r-t := by
    rw [Int.sub_mul,Int.sub_mul,Int.one_mul,Int.one_mul]; omega
  rw [this]; omega

/-- Two PF labels with pure returns of the same kind coincide. -/
theorem pureOne119 (hr : S.Atom r) (hp : S.PF p) (hq : S.PF q) {x y : Nat}
    (e : p+s=(x:Int)*r) (e' : q+s=(y:Int)*r) : p=q := by
  apply Classical.byContradiction
  intro ne
  rcases Nat.le_total y x with l|l
  · apply S.excludes hq hp (Ne.symm ne)
    have := S.natMul119 hr.1 (x-y)
    apply S.via this
    have : ((x-y:Nat):Int)=(x:Int)-(y:Int) := by omega
    rw [this,Int.sub_mul]; omega
  · apply S.excludes hp hq ne
    have := S.natMul119 hr.1 (y-x)
    apply S.via this
    have : ((y-x:Nat):Int)=(y:Int)-(x:Int) := by omega
    rw [this,Int.sub_mul]; omega

def Leaf (r t s p : Int) := ∃ x y : Nat, p+s=(x:Int)*r+(y:Int)*t

/-- Centre-return pigeonhole: on the level `s+f=t+h` with the full row `r+f`,
three distinct PF labels cannot all return into `⟨r,t⟩` at `s`. -/
theorem threeCenter119 (hr : S.Atom r) (ht : S.Atom t) (hh : S.PF h)
    (row : S.Admissible (r+f)) (lev : s+f=t+h)
    {p₁ p₂ p₃ : Int} (h₁ : S.PF p₁) (h₂ : S.PF p₂) (h₃ : S.PF p₃)
    (n₁ : p₁≠p₂) (n₂ : p₁≠p₃) (n₃ : p₂≠p₃)
    (l₁ : Leaf r t s p₁) (l₂ : Leaf r t s p₂) (l₃ : Leaf r t s p₃) : False := by
  -- each return is pure r (y=0) or pure t (x=0)
  have kind : ∀ p, S.PF p → Leaf r t s p →
      (∃ x : Nat, p+s=(x:Int)*r) ∨ (∃ y : Nat, p+s=(y:Int)*t) := by
    rintro p hp ⟨x,y,e⟩
    by_cases a : x=0
    · subst a; exact .inr ⟨y,by simpa using e⟩
    by_cases b : y=0
    · subst b; exact .inl ⟨x,by simpa using e⟩
    exact (S.centerPure119 hr ht hh hp row lev e (by omega) (by omega)).elim
  have same : ∀ p q, S.PF p → S.PF q →
      ((∃ x : Nat, p+s=(x:Int)*r) ∧ (∃ x : Nat, q+s=(x:Int)*r)) ∨
      ((∃ y : Nat, p+s=(y:Int)*t) ∧ (∃ y : Nat, q+s=(y:Int)*t)) → p=q := by
    rintro p q hp hq (⟨⟨x,e⟩,⟨y,e'⟩⟩|⟨⟨x,e⟩,⟨y,e'⟩⟩)
    · exact S.pureOne119 hr hp hq e e'
    · exact S.pureOne119 ht hp hq e e'
  rcases kind _ h₁ l₁ with a|a <;> rcases kind _ h₂ l₂ with b|b <;>
    rcases kind _ h₃ l₃ with c|c
  all_goals first
    | exact n₁ (same _ _ h₁ h₂ (.inl ⟨a,b⟩))
    | exact n₁ (same _ _ h₁ h₂ (.inr ⟨a,b⟩))
    | exact n₂ (same _ _ h₁ h₃ (.inl ⟨a,c⟩))
    | exact n₂ (same _ _ h₁ h₃ (.inr ⟨a,c⟩))
    | exact n₃ (same _ _ h₂ h₃ (.inl ⟨b,c⟩))
    | exact n₃ (same _ _ h₂ h₃ (.inr ⟨b,c⟩))

/-- E10 §3.2: on a path `r—s—t` whose two sums are unique in `S`, three distinct
PF labels returning into `⟨r,t⟩` at the centre force one common full witness,
unless three full rows share a level (then the type is at most four). -/
theorem uniquePath119 (hr : S.Atom r) (hs : S.Atom s) (ht : S.Atom t)
    (hu : S.Atom u) (hv : S.Atom v)
    (cover : ∀ z, S.Atom z → z=r ∨ z=s ∨ z=t ∨ z=u ∨ z=v)
    (rs : S.RigidNG r s) (st : S.RigidNG s t)
    (hfr : S.PF fr) (hfs : S.PF fs) (hft : S.PF ft)
    (rowR : S.Admissible (r+fr)) (rowS : S.Admissible (s+fs)) (rowT : S.Admissible (t+ft))
    {p₁ p₂ p₃ : Int} (h₁ : S.PF p₁) (h₂ : S.PF p₂) (h₃ : S.PF p₃)
    (n₁ : p₁≠p₂) (n₂ : p₁≠p₃) (n₃ : p₂≠p₃)
    (l₁ : Leaf r t s p₁) (l₂ : Leaf r t s p₂) (l₃ : Leaf r t s p₃) :
    S.Bound 4 ∨ (fr=fs ∧ fs=ft) := by
  have a := S.rigidAlign rs hr hs hfr hfs rowR rowS
  have b := S.rigidAlign st hs ht hfs hft rowS rowT
  by_cases x : fr=fs
  · by_cases y : fs=ft
    · exact .inr ⟨x,y⟩
    have lev : s+fr=t+ft := by have := b.resolve_left y; omega
    have row : S.Admissible (r+fr) := rowR
    exact (S.threeCenter119 hr ht hft row lev h₁ h₂ h₃ n₁ n₂ n₃ l₁ l₂ l₃).elim
  by_cases y : fs=ft
  · have lev : s+ft=r+fr := by have := a.resolve_left x; omega
    have swap : ∀ p, Leaf r t s p → Leaf t r s p := by
      rintro p ⟨i,j,e⟩; exact ⟨j,i,by omega⟩
    exact (S.threeCenter119 ht hr hfr rowT lev h₁ h₂ h₃ n₁ n₂ n₃
      (swap _ l₁) (swap _ l₂) (swap _ l₃)).elim
  -- three distinct labels on one common level
  have e1 := a.resolve_left x
  have e2 := b.resolve_left y
  left
  exact S.threeBound (K:=r+fr) (a:=r) (b:=s) (c:=t)
    ⟨rowR,by rw [show r+fr-r=fr by omega]; exact hfr,
      by rw [show r+fr-s=fs by omega]; exact hfs,
      by rw [show r+fr-t=ft by omega]; exact hft,
      S.via (hfr.2 _ hr.1 hr.2.1) (by omega),cover⟩ hu hv
end P20.NS
