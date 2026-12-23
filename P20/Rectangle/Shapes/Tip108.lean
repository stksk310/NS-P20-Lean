module

public import P20.Rectangle.Shapes.Close108

@[expose] public section

namespace P20.NS
variable (S : NS) {a b x y c : Int} {k l d e R V i j r v : Nat}

theorem tipRange108 (f : S.Stair108 a b x y c k l d e R V)
    (u : S.Tip108 a x y i j) (_hi : i≤k) (hj : j≤l) :
    (i=1 ∧ j=e) ∨ (1<i ∧ j<e) := by
  have ax := f.nd
  simp at ax
  have ip : 1≤i := by
    by_cases h : i=0
    · have q := u.1
      simp only [Touch108,h,zeroMult,Int.zero_add] at q
      have := S.shortSingle f.ycrit (show j<l+1 by omega) _ f.ha q
      omega
    omega
  by_cases h : e≤j
  · have p : S.Touch108 a x y 1 e := by
      simpa [Touch108,Int.add_comm] using f.ey.1
    have := u.2 _ _ ip h p
    omega
  have := S.touchBound108 (S.flipAxis108 f.toRect108) (S.swapTouch108 u.1)
    hj f.ey (by omega)
  omega

theorem tipUnique108 (f : S.Stair108 a b x y c k l d e R V)
    (u : S.Tip108 a x y i j) (hi : i≤k) (hj : j≤l)
    (p : Point108 a x y i j r v c) {s w} (q : Point108 a x y i j s w c) :
    s=r ∧ w=v := by
  rcases S.tipRange108 f u hi hj with ⟨rfl,rfl⟩|⟨a0,b0⟩
  · have := S.lowUnique108 f p
    have := S.lowUnique108 f q
    omega
  exact S.stairUnique108 f p q hi a0 b0

theorem tipBlock108 (f : S.Rect108 a b x y c k l)
    (u : S.Tip108 a x y i j) (hi : i≤k) (hj : j≤l)
    {z} (ok : S.mem (mult x i+mult y j-a-z)) :
    ¬ S.Uses z b ∧ ¬ S.Uses z x ∧ ¬ S.Uses z y := by
  have nd := f.nd
  simp at nd
  have pos : 0<i ∧ 0<j := by
    have p := u.1
    by_cases h : i=0
    · simp only [Touch108,h,zeroMult,Int.zero_add] at p
      have := S.shortSingle f.ycrit (show j<l+1 by omega) _ f.ha p
      omega
    by_cases h' : j=0
    · simp only [Touch108,h',zeroMult,Int.add_zero] at p
      have := S.shortSingle f.xcrit (show i<k+1 by omega) _ f.ha p
      omega
    omega
  refine ⟨?_,?_,?_⟩
  · intro h
    have := f.eq
    unfold Uses at h
    exact S.gap (S.via (S.add (S.add ok h) (S.add (S.diffMult f.hi.1 hi)
      (S.diffMult f.hj.1 hj))) (by omega))
  · intro h
    have := predMult x pos.1
    unfold Uses at h
    have := u.2 (i-1) j (by omega) (by omega) (S.via (S.add ok h) (by omega))
    omega
  intro h
  have := predMult y pos.2
  unfold Uses at h
  have := u.2 i (j-1) (by omega) (by omega) (S.via (S.add ok h) (by omega))
  omega

theorem tipAxes108 (f : S.Stair108 a b x y c k l d e R V)
    (u : S.Tip108 a x y i j) (hi : i≤k) (hj : j≤l)
    (p : Point108 a x y i j r v c) :
    S.Single (mult a r) a ∧ S.Single (mult c v) c := by
  have eq := p
  unfold Point108 at eq
  rw [nextMult a] at eq
  have avoid {z} (ok : S.mem (mult x i+mult y j-a-z)) (w : S.mem z) :
      ∃ s t, z=mult a s+mult c t := by
    obtain ⟨h,b,g⟩ := S.tipBlock108 f.toRect108 u hi hj ok
    obtain ⟨s,t,e⟩ := S.extractak_ f.toFrame w h b g
    exact ⟨s,t,by simpa [word5] using e⟩
  have sa := S.mult_mem f.ha.1 r
  have sc := S.mult_mem f.hk.1 v
  have left := S.tipBlock108 f.toRect108 u hi hj
    (z:=mult a r) (S.via sc (by omega))
  have right := S.tipBlock108 f.toRect108 u hi hj
    (z:=mult c v) (S.via sa (by omega))
  constructor
  · intro z hz h
    rcases f.gen _ hz with rfl|rfl|rfl|rfl|rfl
    · exact (left.2.1 h).elim
    · rfl
    · exact (left.1 h).elim
    · exact (left.2.2 h).elim
    unfold Uses at h
    obtain ⟨s,t,w⟩ := avoid (S.via (S.add sc f.hk.1) (by omega)) h
    have := S.tipUnique108 f u hi hj p (s:=s) (w:=v+t+1) (by
      unfold Point108
      rw [nextMult a,nextMult z,mult_split z];omega)
    omega
  intro z hz h
  rcases f.gen _ hz with rfl|rfl|rfl|rfl|rfl
  · exact (right.2.1 h).elim
  · unfold Uses at h
    obtain ⟨s,t,w⟩ := avoid (S.via (S.add sa f.ha.1) (by omega)) h
    have := S.tipUnique108 f u hi hj p (s:=r+s+1) (w:=t) (by
      unfold Point108
      rw [nextMult z,nextMult z,mult_split z];omega)
    omega
  · exact (right.1 h).elim
  · exact (right.2.2 h).elim
  · rfl
end P20.NS
