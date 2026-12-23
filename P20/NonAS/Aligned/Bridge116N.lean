module

public import P20.NonAS.Aligned.Orbit116N
public import P20.NonAS.Aligned.Knap116N

@[expose] public section

namespace P20.NS
open P20.Knap116N
variable (S : NS) {c k g η θ n m : Int}

/-- Interface between the aligned case and the abstract knapsack model:
each external PF `p` sits at depth `dep p ∈ [0,N]`, the reflection `p ↦ η-p` is `x ↦ N-x`,
externals are points of deficiency one, maximal in the box, and `dep` is injective on externals. -/
def EnvelopeNG (g η : Int) : Prop :=
  ∃ (r s β γ N : Nat) (G : Nat → Nat) (dep : Int → Nat),
    Knap r s β γ N G ∧ 0 < r ∧ r < s ∧ 0 < β ∧
    (∀ p, S.ExternalNG g p → dep p ≤ N ∧ dep (η-p) = N - dep p ∧
        G N = G (dep p) + G (N - dep p) + 1 ∧ Max r s β γ N G (dep p)) ∧
    (∀ p q, S.ExternalNG g p → S.ExternalNG g q → dep p = dep q → p = q)

/-- The envelope closes the aligned obligation: externals form one reflection orbit. -/
theorem envelopeOrbit (t : S.AlignedNG c k g η θ n m) (e : S.EnvelopeNG g η) :
    ∀ p q, S.ExternalNG g p → S.ExternalNG g q → q=p ∨ q=η-p := by
  obtain ⟨r, s, β, γ, N, G, dep, kn, hr, hrs, hβ, ext, inj⟩ := e
  have refl : ∀ p, S.ExternalNG g p → S.ExternalNG g (η-p) := fun p h => (S.reflectExternal t h).1
  -- the lower representative of an orbit
  have lo : ∀ p, S.ExternalNG g p → ∃ p', S.ExternalNG g p' ∧ (p' = p ∨ p' = η-p) ∧
      dep p' + dep p' ≤ N ∧ G N = G (dep p') + G (N - dep p') + 1 ∧
      Max r s β γ N G (dep p') ∧ Max r s β γ N G (N - dep p') := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := ext p hp
    obtain ⟨h1', h2', h3', h4'⟩ := ext (η-p) (refl p hp)
    by_cases hl : dep p + dep p ≤ N
    · exact ⟨p, hp, .inl rfl, hl, h3, h4, by rw [← h2]; exact h4'⟩
    · refine ⟨η-p, refl p hp, .inr rfl, by omega, h3', h4', ?_⟩
      rw [show N - dep (η-p) = dep p by omega]; exact h4
  intro p q hp hq
  obtain ⟨p', hp', ep, l1, d1, m1, n1⟩ := lo p hp
  obtain ⟨q', hq', eq, l2, d2, m2, n2⟩ := lo q hq
  have := orbit kn hr hrs hβ l1 l2 d1 d2 m1 n1 m2 n2
  have e := inj p' q' hp' hq' this
  rcases ep with rfl | rfl <;> rcases eq with rfl | rfl
  · exact .inl e.symm
  · right; omega
  · right; omega
  · left; omega

theorem envelopeBound (t : S.AlignedNG c k g η θ n m) (e : S.EnvelopeNG g η) : S.Bound 4 :=
  S.orbitBound (S.envelopeOrbit t e)
end P20.NS
