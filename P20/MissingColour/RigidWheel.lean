module

public import P20.MissingColour.Wheel

@[expose] public section

namespace P20.NS
variable (S : NS) {p : Int} {x : Ix5 → Int} {i : Ix5} {a b c d : Nat}

theorem wCross (t : S.Wheel x p) (r : WRow x p i a b) (s : WRow x p i c d)
    (l : c<a) : False := by
  have lt : b<d := by
    apply Nat.lt_of_not_ge
    intro h
    have u := strictMult (t.atom (i+1)).2.1 l
    have w := S.pos (S.diffMult (t.atom (i+2)).1 h)
    unfold WRow at *
    omega
  rcases S.wSigns t with plus|minus
  · obtain ⟨e,f,_,_,v,_⟩ := S.wChoose t (i+1)
    have le := plus i _ _ _ _ s v
    unfold WRow at r s v
    rw [(by decide : ∀ i : Ix5, i+1+1=i+2) i] at v
    have h := S.add (S.usesDiff (t.atom (i+1)) l)
      (S.add (S.mult_mem (t.atom (i+2)).1 b) (S.diffMult (t.atom (i+2)).1 le))
    apply S.wheelForbid t (i+1) (i+1) ((by decide : ∀ i : Ix5, i+1≠i+1+1) i)
      ((by decide : ∀ i : Ix5, i+1≠i+1+2) i)
    exact S.via (S.add h (S.mult_mem (t.atom (i+1+2)).1 f)) (by omega)
  · obtain ⟨e,f,_,_,v,_⟩ := S.wChoose t (i+4)
    have h := minus (i+4) e f a b v (by rw [(by decide : ∀ i : Ix5, i+4+1=i) i]; exact r)
    unfold WRow at r s v
    rw [(by decide : ∀ i : Ix5, i+4+2=i+1) i] at v
    have z := S.add (S.usesDiff (t.atom (i+2)) lt)
      (S.add (S.mult_mem (t.atom (i+1)).1 c) (S.diffMult (t.atom (i+1)).1 (Nat.le_of_lt h)))
    apply S.wheelForbid t (i+4) (i+2) ((by decide : ∀ i : Ix5, i+2≠i+4+1) i)
      ((by decide : ∀ i : Ix5, i+2≠i+4+2) i)
    exact S.via (S.add z (S.mult_mem (t.atom (i+4+1)).1 e)) (by omega)

theorem wUnique (t : S.Wheel x p) (r : WRow x p i a b) (s : WRow x p i c d) :
    a=c ∧ b=d := by
  have h := Nat.le_of_not_lt (S.wCross t r s)
  have k := Nat.le_of_not_lt (S.wCross t s r)
  have eq : a=c := by omega
  subst c
  unfold WRow at *
  have pos := (t.atom (i+2)).2.1
  by_cases l : b<d
  · have := strictMult pos l; omega
  by_cases m : d<b
  · have := strictMult pos m; omega
  omega

structure WheelRows (x : Ix5 → Int) (p : Int) (A B : Ix5 → Nat) : Prop where
  eq : ∀ i, WRow x p i (A i) (B i)
  left : ∀ i, 0<A i
  right : ∀ i, 0<B i

theorem wMixed (t : S.Wheel x p) : ∃ A B, WheelRows x p A B := by
  have h (i) : ∃ a b, WRow x p i a b ∧ 0<a ∧ 0<b := by
    obtain ⟨a,b,c,d,r,s,u,v⟩ := S.wChoose t i
    have := S.wUnique t r s
    exact ⟨a,b,r,by omega,u⟩
  obtain ⟨A,r⟩ := Classical.skolem.mp h
  obtain ⟨B,r⟩ := Classical.skolem.mp r
  exact ⟨A,B,fun i => (r i).1,fun i => (r i).2.1,fun i => (r i).2.2⟩

theorem wBlocks (t : S.Wheel x p) (r : WRow x p i a b) :
    S.Single (mult (x (i+1)) a) (x (i+1)) ∧ S.Single (mult (x (i+2)) b) (x (i+2)) := by
  have h : ∀ z, S.Atom z → S.Uses (p+x i) z → z=x (i+1) ∨ z=x (i+2) :=
    fun z hz u => by simpa using (t.row i z hz).mp u
  have left := S.mult_mem (t.atom (i+1)).1 a
  have right := S.mult_mem (t.atom (i+2)).1 b
  have eq := r
  unfold WRow at eq
  constructor
  · intro z hz w
    apply (h z hz (S.usesMore w (S.via right (by omega)))).resolve_right
    intro e
    subst z
    obtain ⟨k',l',u'⟩ := S.binaryWord w (y:=x (i+1)) (z:=x (i+2)) (by
      intro y hy v
      exact h y hy (S.usesMore v (S.via (S.add right (t.atom (i+2)).1) (by omega))))
    have s' : WRow x p i k' (b+(l'+1)) := by unfold WRow; rw [mult_split,nextMult]; omega
    have := S.wUnique t r s'
    omega
  · intro z hz w
    apply (h z hz (S.usesMore w (S.via left (by omega)))).resolve_left
    intro e
    subst z
    obtain ⟨k,l,u⟩ := S.binaryWord w (y:=x (i+1)) (z:=x (i+2)) (by
      intro y hy v
      exact h y hy (S.usesMore v (S.via (S.add left (t.atom (i+1)).1) (by omega))))
    have s : WRow x p i (a+(k+1)) l := by unfold WRow; rw [mult_split,nextMult]; omega
    have := S.wUnique t r s
    omega
end P20.NS
