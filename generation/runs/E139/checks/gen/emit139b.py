"""E139: emit PairCAll139.lean (the E89 chain over all kept pairs, restricted to a common empty column)."""
import sys
K = [11,12,13,14,15,16,17,18,19,20,22,23,24,25,26,27,28,29,30,31,32]
out_dir = sys.argv[1]

o = [f"import PairC_{u}_{v}" for u in K for v in K if u <= v]
o.append("""import Pair139
/-! E139: the E89 certificates of pairs with a common empty column cover every kept pair. -/
namespace P20.Chk
/-- Certified pair (common empty column): every admissible renaming with `keepC` has a passing chain. -/
def PairCertC (u v : Nat) : Prop := ∀ perm, perm ∈ P96 → exclBB u v perm = false → keepC u v perm = true →
  ∃ ch, pairOK (sel89.getD u []) (sel89.getD v []) perm ch = true
""")
for u in K:
    for v in K:
        if u <= v:
            o.append(f"theorem pc_{u}_{v} : PairCertC {u} {v} := fun perm hp hx hk => "
                     f"chunkC_sound sel89 P96 {u} {v} _ PairC_{u}_{v}.ok PairC_{u}_{v}.cover perm hp hx hk")
for u in K:
    alts = " | ".join(f"exact pc_{u}_{v}" for v in K if u <= v)
    o.append(f"""theorem rowC_{u} (v : Nat) (hv : v ∈ kept89) (hle : {u} ≤ v) : PairCertC {u} v := by
  simp only [kept89, List.mem_cons, List.mem_nil_iff, or_false] at hv
  rcases hv with {'|'.join(['rfl']*len(K))} <;> first | omega | {alts}""")
alts = " | ".join(f"exact rowC_{u} v hv hle" for u in K)
o.append(f"""/-- All 21×21 ordered kept selection pairs (u ≤ v), restricted to a common empty column. -/
theorem pairAllC139 (u v : Nat) (hu : u ∈ kept89) (hv : v ∈ kept89) (hle : u ≤ v) : PairCertC u v := by
  simp only [kept89, List.mem_cons, List.mem_nil_iff, or_false] at hu
  rcases hu with {'|'.join(['rfl']*len(K))} <;> first | {alts}
end P20.Chk""")
open(f"{out_dir}/PairCAll139.lean", "w").write("\n".join(o) + "\n")

