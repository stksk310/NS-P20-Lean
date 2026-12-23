module

public import P20.Reduction.Close106

@[expose] public section

namespace P20.NS
variable (S : NS) {c k g a b d p q y D : Int}

/-! E119X foundation for `ExchangeCase` (E10 §2): the packet level `K=F+c`
has no core factor, every external label lies in the residual lattice, and
for a residual common divisor `D>1` both core shifts `p±(k-c)` lie in `S`. -/

/-- CORE (E10 §2.2): a divisor of the packet level never uses a core atom. -/
theorem core119 (t : S.PacketNG c k g) (hz : S.mem (S.F+c-y)) :
    ¬ S.Uses y c ∧ ¬ S.Uses y k := by
  have e := t.eq
  constructor
  · intro u
    have h := S.add u hz
    exact S.gap (S.via h (by omega))
  · intro u
    have h := S.add u hz
    exact t.label.1.1 (S.via h (by omega))

/-- Sums of lists of multiples of `D` are multiples of `D`. -/
theorem sumDvd119 (w : List Int) (h : ∀ z ∈ w, D ∣ z) : D ∣ w.sum := by
  induction w with
  | nil => exact Int.dvd_zero D
  | cons z w ih =>
    rw [List.sum_cons]
    exact Int.dvd_add (h z (by simp)) (ih (fun x hx => h x (by simp [hx])))

/-- An element whose factorizations avoid two atoms is a multiple of any common
divisor of the other three. -/
theorem avoidDvd119 (f : S.Frame c k a b d) (hv : S.mem v)
    (nc : ¬ S.Uses v c ∨ D ∣ c) (nk : ¬ S.Uses v k ∨ D ∣ k)
    (da : D ∣ a) (db : D ∣ b) (dd : D ∣ d) : D ∣ v := by
  obtain ⟨w,hw,e⟩ := S.factor hv
  rw [← e]
  apply sumDvd119
  intro z hz
  have az := hw z hz
  have u : S.Uses v z := (S.fullSupport az).mpr ⟨w,⟨hw,e⟩,hz⟩
  rcases f.gen z az with h|h|h|h|h
  · exact h ▸ da
  · subst h; rcases nc with n|n
    · exact (n u).elim
    · exact n
  · subst h; rcases nk with n|n
    · exact (n u).elim
    · exact n
  · exact h ▸ db
  · exact h ▸ dd

/-- No integer `D>1` divides all five atoms. -/
theorem noCommon119 (f : S.Frame c k a b d) (D : Int) (one : 1<D)
    (dc : D ∣ c) (dk : D ∣ k) (da : D ∣ a) (db : D ∣ b) (dd : D ∣ d) : False := by
  have all : ∀ v, S.mem v → D ∣ v := fun v hv =>
    S.avoidDvd119 f hv (.inr dc) (.inr dk) da db dd
  have x := all _ (S.tail (a:=S.F+1) (by omega))
  have y := all _ (S.tail (a:=S.F+2) (by omega))
  have z := Int.dvd_sub y x
  rw [show S.F+2-(S.F+1)=1 by omega] at z
  have := Int.le_of_dvd (by omega) z
  omega

/-- Every external label is a multiple of a residual common divisor. -/
theorem externalDvd119 (t : S.PacketNG c k g) (f : S.Frame c k a b d)
    (da : D ∣ a) (db : D ∣ b) (dd : D ∣ d) (hp : S.ExternalNG g p) : D ∣ p := by
  have e := t.eq
  have m := S.lastPF.2 _ t.left.1 t.left.2.1
  have kD : D ∣ S.F+c := by
    have s := fun r (hr : S.Atom r) => (S.packetSupport t hr)
    refine S.avoidDvd119 f (by rw [show S.F+c=S.F+c by rfl]; exact m) (.inl ?_) (.inl ?_) da db dd
    · intro u; exact ((s c t.left).mp u).1 rfl
    · intro u; exact ((s k t.right).mp u).2 rfl
  obtain ⟨xm,_,_⟩ := t.packet p hp
  have xD : D ∣ S.F+c-p := by
    refine S.avoidDvd119 f xm (.inl ?_) (.inl ?_) da db dd
    · intro u; exact (t.deletion p hp c t.left u).1 rfl
    · intro u; exact (t.deletion p hp k t.right u).2.1 rfl
  have := Int.dvd_sub kD xD
  rwa [show S.F+c-(S.F+c-p)=p by omega] at this

/-- E10 (2.4): with a residual common divisor `D>1`, every factorization of
`p+c` contains `k` and every factorization of `p+k` contains `c`, so both
shifts `p-(k-c)` and `p+(k-c)` are in `S`. -/
theorem unitShift119 (t : S.PacketNG c k g) (f : S.Frame c k a b d) (D : Int) (one : 1<D)
    (da : D ∣ a) (db : D ∣ b) (dd : D ∣ d) (hp : S.ExternalNG g p) :
    S.mem (p+c-k) ∧ S.mem (p+k-c) := by
  have pD := S.externalDvd119 t f da db dd hp
  have pf := hp.1.1
  have sc := pf.2 _ t.left.1 t.left.2.1
  have sk := pf.2 _ t.right.1 t.right.2.1
  have ncc : ¬ S.Uses (p+c) c := by unfold Uses; rw [show p+c-c=p by omega]; exact pf.1
  have nkk : ¬ S.Uses (p+k) k := by unfold Uses; rw [show p+k-k=p by omega]; exact pf.1
  -- a multiple of `D` on one core forces the other core
  have cTok : D ∣ c → D ∣ k := fun dc => by
    have := S.avoidDvd119 f sk (.inr dc) (.inl nkk) da db dd
    have := Int.dvd_sub this pD
    rwa [show p+k-p=k by omega] at this
  have kToc : D ∣ k → D ∣ c := fun dk => by
    have := S.avoidDvd119 f sc (.inl ncc) (.inr dk) da db dd
    have := Int.dvd_sub this pD
    rwa [show p+c-p=c by omega] at this
  constructor
  · apply Classical.byContradiction
    intro no
    have v := S.avoidDvd119 f sc (.inl ncc) (.inl no) da db dd
    have dc : D ∣ c := by
      have := Int.dvd_sub v pD
      rwa [show p+c-p=c by omega] at this
    exact S.noCommon119 f D one dc (cTok dc) da db dd
  · apply Classical.byContradiction
    intro no
    have v := S.avoidDvd119 f sk (.inl no) (.inl nkk) da db dd
    have dk : D ∣ k := by
      have := Int.dvd_sub v pD
      rwa [show p+k-p=k by omega] at this
    exact S.noCommon119 f D one (kToc dk) dk da db dd
end P20.NS
