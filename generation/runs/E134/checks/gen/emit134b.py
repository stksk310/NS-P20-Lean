"""E134: emit PairEAll134.lean (the pruned E89 chain over all kept pairs) and Disp134.lean
(each single-cell colour also yields an empty column among `empties u`)."""
import sys
K = [11,12,13,14,15,16,17,18,19,20,22,23,24,25,26,27,28,29,30,31,32]
out_dir = sys.argv[1]

o = [f"import PairE_{u}_{v}" for u in K for v in K if u <= v]
o.append("""import Pair134
/-! E134: the E89 certificates that survive the empty-column condition cover every kept pair. -/
namespace P20.Chk
/-- Certified pair (pruned): every admissible renaming that survives `keepE` has a passing chain. -/
def PairCertE (u v : Nat) : Prop := ∀ perm, perm ∈ P96 → exclBB u v perm = false → keepE u v perm = true →
  ∃ ch, pairOK (sel89.getD u []) (sel89.getD v []) perm ch = true
""")
for u in K:
    for v in K:
        if u <= v:
            o.append(f"theorem pe_{u}_{v} : PairCertE {u} {v} := fun perm hp hx hk => "
                     f"chunkE_sound sel89 P96 {u} {v} _ PairE_{u}_{v}.ok PairE_{u}_{v}.cover perm hp hx hk")
for u in K:
    alts = " | ".join(f"exact pe_{u}_{v}" for v in K if u <= v)
    o.append(f"""theorem rowE_{u} (v : Nat) (hv : v ∈ kept89) (hle : {u} ≤ v) : PairCertE {u} v := by
  simp only [kept89, List.mem_cons, List.mem_nil_iff, or_false] at hv
  rcases hv with {'|'.join(['rfl']*len(K))} <;> first | omega | {alts}""")
alts = " | ".join(f"exact rowE_{u} v hv hle" for u in K)
o.append(f"""/-- All 21×21 ordered kept selection pairs (u ≤ v), pruned by the empty column. -/
theorem pairAllE134 (u v : Nat) (hu : u ∈ kept89) (hv : v ∈ kept89) (hle : u ≤ v) : PairCertE u v := by
  simp only [kept89, List.mem_cons, List.mem_nil_iff, or_false] at hu
  rcases hu with {'|'.join(['rfl']*len(K))} <;> first | {alts}
end P20.Chk""")
open(f"{out_dir}/PairEAll134.lean", "w").write("\n".join(o) + "\n")

famA = set(range(11)) | {21}
d = ["import Disp128", "import Pair134", """/-! E134: `colour128` with the empty column.  Besides the E89 colour, each kept selection `u`
    names an empty column among the atoms `empties u` (E123A `resS*`; E125H `schemaB_H125` and
    `schemaC_H125`; for S24 the dichotomy of E127Q). -/
namespace P20.Chk
open P20 P20.NS

variable {S : NS} {l g : List Int} {p q a x i j k : Int} {m : Nat}

/-- Some atom among `empties u` is an empty column. -/
def EmptyAt (S : NS) (u : Nat) (f : Nat → Int) : Prop := ∃ e, e ∈ empties u ∧ ¬ S.FullAt (f e)

theorem colour134 (C : S.SingleCell125 l g p q a x i j k m) :
    ∃ i' j' k' u, u ∈ kept89 ∧ Colour128 S a x i' j' k' p (sel89.getD u []) ∧
      (u = 14 → Nonempty (S.FormBData125 l g p q a x i' j' k' m) ∧ S.Uses (q + x) i') ∧
      EmptyAt S u (atomF a x i' j' k') := by
  have hq : S.F - p = q := by have := C.pq; omega
  have C88 : Cell88 S a x i j k p := ⟨C.t.asym, C.fr, C.hp, by have := C.pq; have := C.pqNe; omega,
    C.cell, C.onlyP, by rw [hq]; exact C.onlyQ, C.kx, C.t.no⟩
  obtain ⟨i', j', k', t, C', tl, tg, sel, hs, hsel, _, hr⟩ := e88 C88
  have hs' : sel ∈ selsOf (tabOf S a x i' j' k' p (S.F - p)) := by rw [tg]; exact hsel
  have K := fun u hu hR => mkColour C' sel hs' hr u hu hR
  rw [hq] at tg
  have C2 : S.SingleCell125 l g p q a x i' j' k' m := { C with fr := C'.fr }
  have hr' : ∀ r sw, sw ∈ sel.getD r [] → ∃ cs, RowWord (atomF a x i' j' k') p q r sw cs :=
    fun r sw h => (hr r sw h).elim fun cs h => ⟨cs, by rw [← hq]; exact h.1⟩
  have mem := residCover t tl sel hs
  simp only [R33, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at mem
  rcases mem with """ + " | ".join(["h"] * 33)]
B = set(range(14, 21)) | {22}
for u in range(33):
    d.append("  · obtain ⟨rfl, rfl⟩ := h")
    if u in famA:
        d.append(f"    exact (resS{u} C2 tg hr').elim"); continue
    if u in (11, 12, 13, 32):
        emp = f"⟨2, by decide, resS{u} C2 tg hr'⟩"
    elif u in B:
        emp = f"(resS{u} C2 tg hr').elim fun F => ⟨2, by decide, (schemaB_H125 F).1⟩"
    elif u in (23, 25, 26):
        emp = f"(resS{u} C2 tg hr').elim fun F => ⟨4, by decide, (schemaC_H125 F).1⟩"
    elif u in range(27, 32):
        emp = f"(resS{u} C2 tg hr').elim fun F => ⟨2, by decide, (schemaC_H125 F).1⟩"
    else:  # 24
        emp = ("by\n      by_cases ha : S.FullAt a\n      · exact ⟨3, by decide, fun hj => resS24 C2 tg hr' ha hj⟩\n"
               "      · exact ⟨0, by decide, ha⟩")
    if u == 14:
        d.append(f"""    refine ⟨i', j', k', 14, by decide, K 14 (by decide) rfl, fun _ => ⟨resS14 C2 tg hr', ?_⟩, {emp}⟩
    obtain ⟨A, B, hA, hB, e⟩ := rowWord2 (hr' 6 [2, 3] (by simp))
    exact usesWord2 C'.fr A B hA hB (by simpa [sideVal, atomF] using e)""")
    else:
        d.append(f"    exact ⟨i', j', k', {u}, by decide, K {u} (by decide) rfl, fun h => absurd h (by decide),\n      {emp}⟩")
d.append("\nend P20.Chk")
open(f"{out_dir}/Disp134.lean", "w").write("\n".join(d) + "\n")
