module

public import P20.Rectangle.Stairs.Fix110

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y z w p q : Int} {k l u v i j n I J N d e h m M : Nat}

def Corner110 (l i j h n : Nat) :=
  (i=0 ∨ j=0) ∧ ¬Fit110 5 l i j h n ∧
  (0<i → Fit110 5 l (i-1) j h n) ∧ (0<j → Fit110 5 l i (j-1) h n) ∧
  (0<h → Fit110 5 l i j (h-1) n) ∧ (0<n → Fit110 5 l i j h (n-1))

theorem down110 (full : S.Full110 a b x y c 5 l)
    (f : S.Rect108 a b x y c 5 l) (q0 : S.P q) (sum : p+q=S.F)
    (hz : S.Atom z) (eq : p+b=Word110 x y a c i j h n+z) :
    Fit110 5 l i j h n := by
  apply S.fitWord110 f full
  exact ⟨S.add (S.add (S.add (S.mult_mem f.hi.1 i) (S.mult_mem f.hj.1 j))
    (S.mult_mem f.ha.1 h)) (S.mult_mem f.hk.1 n),
    S.via (q0.1.2 _ hz.1 hz.2.1) (by omega)⟩

theorem outsideWord110 (f : S.Mix109 a b x y c 5 l 0 0) (hp : S.P p) :
    ∃ i j h n, p+b=Word110 x y a c i j h n ∧ (i=0 ∨ j=0) := by
  obtain ⟨A,I,J,C,r⟩ := S.extractaijk_ f.toFrame (hp.1.2 _ f.hx.1 f.hx.2.1)
    (S.noLoop hp.1 _)
  let d := min I J
  have step := scalePair109 f.swap d
  simp only [Nat.zero_add,Nat.mul_one] at step
  have h1 := mult_split x (I-d) d
  have h2 := mult_split y (J-d) d
  rw [Nat.sub_add_cancel (Nat.min_le_left _ _)] at h1
  rw [Nat.sub_add_cancel (Nat.min_le_right _ _)] at h2
  refine ⟨I-d,J-d,A+d,C+d,?_,by unfold d;omega⟩
  simp only [Word110,word5,zeroMult,mult_split] at r ⊢;omega

theorem corner110 (f : S.Mix109 a b x y c 5 l 0 0)
    (full : S.Full110 a b x y c 5 l) (asym : S.AS) (hp : S.P p) :
    ∃ i j h n, p+b=Word110 x y a c i j h n ∧ Corner110 l i j h n := by
  obtain ⟨i,j,h,n,r,sep⟩ := S.outsideWord110 f hp
  have hq := S.reflect asym hp
  have sum : p+(S.F-p)=S.F := by omega
  refine ⟨i,j,h,n,r,sep,?_,?_,?_,?_,?_⟩
  · intro fit
    exact hq.1.1 (S.via (S.divWord110 f fit).2 (by omega))
  · intro gt
    have := predMult x gt
    exact S.down110 full f.toRect108 hq sum f.hi (by unfold Word110 at *;omega)
  · intro gt
    have := predMult y gt
    exact S.down110 full f.toRect108 hq sum f.hj (by unfold Word110 at *;omega)
  · intro gt
    have := predMult a gt
    exact S.down110 full f.toRect108 hq sum f.ha (by unfold Word110 at *;omega)
  intro gt
  have := predMult c gt
  exact S.down110 full f.toRect108 hq sum f.hk (by unfold Word110 at *;omega)
end P20.NS
