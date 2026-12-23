module

public import P20.NonAS.Exchange.Form119

@[expose] public section

namespace P20.NS
variable (S : NS) {c k g a b d r s t v : Int}

/-! Centre closure.  If two residual pair sums at a common centre `s` are
rigid, then at most two externals have packets using `s` (E10 Doc 23 §4);
in the exchange setting three such externals are contradictory for every
residual gcd.  This replaces the D=1 proof of Doc 14. -/

/-- A list of copies of `r` and `t` sums to a nonnegative combination. -/
theorem twoSum119 (w : List Int) (h : ∀ z ∈ w, z=r ∨ z=t) :
    ∃ x y : Nat, w.sum=(x:Int)*r+(y:Int)*t := by
  induction w with
  | nil => exact ⟨0,0,by simp⟩
  | cons z w ih =>
    obtain ⟨x,y,e⟩ := ih (fun u hu => h u (by simp [hu]))
    rw [List.sum_cons,e]
    rcases h z (by simp) with j|j
    · exact ⟨x+1,y,by subst j; push_cast; rw [Int.add_mul,Int.one_mul]; omega⟩
    · exact ⟨x,y+1,by subst j; push_cast; rw [Int.add_mul (y:Int),Int.one_mul]; omega⟩

/-- An element avoiding three of the five atoms is a combination of the other two. -/
theorem leafOf119 (cover : ∀ z, S.Atom z → z=r ∨ z=s ∨ z=t ∨ z=c ∨ z=k)
    (hv : S.mem v) (ns : ¬ S.Uses v s) (nc : ¬ S.Uses v c) (nk : ¬ S.Uses v k) :
    ∃ x y : Nat, v=(x:Int)*r+(y:Int)*t := by
  obtain ⟨w,hw,e⟩ := S.factor hv
  rw [← e]
  apply twoSum119
  intro z hz
  have az := hw z hz
  have u : S.Uses v z := (S.fullSupport az).mpr ⟨w,⟨hw,e⟩,hz⟩
  rcases cover z az with j|j|j|j|j
  · exact .inl j
  · exact (ns (j ▸ u)).elim
  · exact .inr j
  · exact (nc (j ▸ u)).elim
  · exact (nk (j ▸ u)).elim

/-- In the packet setting an external whose packet uses a residual atom `s`
returns into the two-leaf monoid of the other residual atoms. -/
theorem centerLeaf119 (t0 : S.PacketNG c k g) {p : Int} (hp : S.ExternalNG g p)
    (cover : ∀ z, S.Atom z → z=r ∨ z=s ∨ z=t ∨ z=c ∨ z=k)
    (hs : S.Atom s) (u : S.Uses (S.F+c-p) s) : Leaf r t s p := by
  obtain ⟨_,_,m,nc,nk,ns⟩ := t0.deletion p hp s hs u
  exact S.leafOf119 cover m ns nc nk

/-- The full witnesses of the three residual atoms, read as a uniform label. -/
theorem uniformOf119 (e : S.Ex119 c k g a b d) {η : Int}
    (ra : S.Admissible (a+η)) (rb : S.Admissible (b+η)) (rd : S.Admissible (d+η)) :
    S.UniformNG c k η := by
  intro z hz zc zk
  rcases S.residual119 e hz zc zk with j|j|j <;> subst j <;> assumption

/-- Exchange centre closure: with rigid sums `r+s` and `s+t` at the centre
`s` (a permutation of the residual atoms), three distinct externals whose
packets use `s` are contradictory. -/
theorem centerClose119 (e : S.Ex119 c k g a b d)
    (perm : (r=a ∧ s=b ∧ t=d) ∨ (r=b ∧ s=a ∧ t=d) ∨ (r=a ∧ s=d ∧ t=b))
    (rs : S.RigidNG r s) (st : S.RigidNG s t)
    {p₁ p₂ p₃ : Int} (h₁ : S.ExternalNG g p₁) (h₂ : S.ExternalNG g p₂) (h₃ : S.ExternalNG g p₃)
    (n₁ : p₁≠p₂) (n₂ : p₁≠p₃) (n₃ : p₂≠p₃)
    (u₁ : S.Uses (S.F+c-p₁) s) (u₂ : S.Uses (S.F+c-p₂) s) (u₃ : S.Uses (S.F+c-p₃) s) : False := by
  have f := e.frame
  have nd := f.nd
  simp at nd
  have cover : ∀ z, S.Atom z → z=r ∨ z=s ∨ z=t ∨ z=c ∨ z=k := by
    intro z hz
    have := f.gen z hz
    rcases perm with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩ <;> subst h1 h2 h3 <;> omega
  have at3 : S.Atom r ∧ S.Atom s ∧ S.Atom t := by
    have := f.hi; have := f.hj; have := f.hk
    rcases perm with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩ <;> subst h1 h2 h3 <;>
      exact ⟨by assumption,by assumption,by assumption⟩
  -- the other two atoms of the frame
  have hu := f.ha; have hv := f.hx
  have cov' : ∀ z, S.Atom z → z=r ∨ z=s ∨ z=t ∨ z=c ∨ z=k := cover
  obtain ⟨qr,hqr,rowR⟩ := e.ng r at3.1
  obtain ⟨qs,hqs,rowS⟩ := e.ng s at3.2.1
  obtain ⟨qt,hqt,rowT⟩ := e.ng t at3.2.2
  rcases S.uniquePath119 at3.1 at3.2.1 at3.2.2 hu hv cov' rs st hqr hqs hqt rowR rowS rowT
      h₁.1.1 h₂.1.1 h₃.1.1 n₁ n₂ n₃
      (S.centerLeaf119 e.packet h₁ cover at3.2.1 u₁)
      (S.centerLeaf119 e.packet h₂ cover at3.2.1 u₂)
      (S.centerLeaf119 e.packet h₃ cover at3.2.1 u₃) with b4|⟨x,y⟩
  · exact e.big b4
  · subst x; subst y
    apply e.none qr hqr
    rcases perm with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩ <;> subst h1 h2 h3
    · exact S.uniformOf119 e rowR rowS rowT
    · exact S.uniformOf119 e rowS rowR rowT
    · exact S.uniformOf119 e rowR rowT rowS
end P20.NS
