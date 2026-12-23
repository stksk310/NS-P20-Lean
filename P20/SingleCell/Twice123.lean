module

public import P20.SingleCell.MidBridge123
public import P20.SingleCell.Single123
public import P20.MissingColour.Extra107

@[expose] public section

/-!
# E123A Twice123: connection theorem for AfterTwo `twice` (E120-T)

E120-T (`E120/proofs/twice.md`): a low colour `p` seen in one column only gives a single cell
(`SingleCell125`, E124P/E125H), which has an empty column besides `x` (`singleEmpty123`, §2).
The rest of E120-T is taken as three explicit hypotheses:

* `SecondLow123` (§3, non-midpoint): no second low colour is seen in exactly one column
  (E89 two colours, E128).
* `SecondMid123` (§3, midpoint): no midpoint colour has exactly one column (E89 mid on the
  121 selections of `e88mid`, E128).
* `Spread123` (§4): the single cell, an empty column, all other low colours in ≥ 2 columns and
  the midpoint in ≥ 2 columns are incompatible (combinatorics of §4 + E102-B NN/MN).

The conclusions have the same statements as `NoSingleCell201` and `Twice201` (E201C).
-/
namespace P20.Chk
open P20 P20.NS

def SecondLow123 : Prop :=
  ∀ S : NS, ∀ l g p q a x i j k m, S.SingleCell125 l g p q a x i j k m →
    ∀ c ∈ l, S.Low c → c ≠ p → c ≠ q → S.seen g c = 1 → False

def SecondMid123 : Prop :=
  ∀ S : NS, ∀ l g p q a x i j k m, S.SingleCell125 l g p q a x i j k m →
    ∀ f ∈ l, S.Mid f → num g (S.MidCol f) = 1 → False

def Spread123 : Prop :=
  ∀ S : NS, ∀ l g p q a x i j k m, S.SingleCell125 l g p q a x i j k m →
    (∃ z, S.Atom z ∧ z ≠ x ∧ ¬ S.FullAt z) →
    (∀ c ∈ l, S.Low c → c ≠ p → c ≠ q → 2 ≤ S.seen g c) →
    (∀ f ∈ l, S.Mid f → 2 ≤ num g (S.MidCol f)) → False

theorem seenPos123 {S : NS} {l g : List Int} {c : Int} (t : S.LargeAS l g) (nc : S.NoCross)
    (mc : c ∈ l) (lo : S.Low c) : 1 ≤ S.seen g c := by
  have o := S.owned120 t nc c mc (by unfold Low at lo; omega)
  obtain ⟨z, mz, _, ⟨r, h, orEq, er⟩, _⟩ := (numPos t.nd).mp o
  have : 0 < S.seen g c := (numPos t.nd).mpr ⟨z, mz, lo, by
    rcases orEq with rfl | rfl
    · exact .inl ⟨h, er⟩
    · exact .inr ⟨h, er⟩⟩
  omega

theorem midColPos123 {S : NS} {l g : List Int} {f : Int} (t : S.LargeAS l g) (nc : S.NoCross)
    (mf : f ∈ l) (md : S.Mid f) : 1 ≤ num g (S.MidCol f) := by
  have o := S.owned120 t nc f mf (by unfold Mid at md; omega)
  obtain ⟨z, mz, _, ⟨r, h, orEq, er⟩, _⟩ := (numPos t.nd).mp o
  have rf : r = f := by unfold Mid at md; rcases orEq with e | e <;> omega
  subst rf
  have : 0 < num g (S.MidCol r) := (numPos t.nd).mpr ⟨z, mz, h, er⟩
  omega

/-- **No single cell** (statement of `NoSingleCell201`) from the §3 and §4 hypotheses. -/
theorem noSingleCell123 (h3 : SecondLow123) (hm : SecondMid123) (h4 : Spread123) :
    ∀ S : NS, ∀ l g p q a x i j k m, S.SingleCell125 l g p q a x i j k m → False := by
  intro S l g p q a x i j k m C
  refine h4 S l g p q a x i j k m C (singleEmpty123 C) ?_ ?_
  · intro c mc lo cp cq
    have := seenPos123 C.t C.nc mc lo
    rcases (show S.seen g c = 1 ∨ 2 ≤ S.seen g c by omega) with e | e
    · exact (h3 S l g p q a x i j k m C c mc lo cp cq e).elim
    · exact e
  · intro f mf md
    have := midColPos123 C.t C.nc mf md
    rcases (show num g (S.MidCol f) = 1 ∨ 2 ≤ num g (S.MidCol f) by omega) with e | e
    · exact (hm S l g p q a x i j k m C f mf md e).elim
    · exact e

/-- **twice** (statement of `Twice201`) from the §3 and §4 hypotheses. -/
theorem twice123 (h3 : SecondLow123) (hm : SecondMid123) (h4 : Spread123) :
    ∀ S : NS, ∀ l g, S.LargeAS l g → S.Visible107 l g → S.NoCross → S.TwoInputs g →
      ∀ p ∈ l, S.Low p → 2 ≤ S.seen g p := by
  intro S l g t _ nc _ p mp lo
  have := seenPos123 t nc mp lo
  rcases (show S.seen g p = 1 ∨ 2 ≤ S.seen g p by omega) with e | e
  · obtain ⟨p', q, a, x, i, j, k, m, _, C⟩ := SingleCell125.ofSeenOne S t nc mp lo e
    exact (noSingleCell123 h3 hm h4 S l g p' q a x i j k m C).elim
  · exact e

end P20.Chk
