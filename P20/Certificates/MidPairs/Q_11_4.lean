module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_11_10_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_10_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 10 default).2.2
    EM_11_10_0.1 true (samePerms.contains EM_11_10_0.1) EM_11_10_0.2.1 EM_11_10_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_10_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_10_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 10 default).2.2
    EM_11_10_1.1 true (samePerms.contains EM_11_10_1.1) EM_11_10_1.2.1 EM_11_10_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_10 : List PEnt := [EM_11_10_0, EM_11_10_1]

theorem CM_11_10_ok : covM (Nat.blt 10 survO.length) (survM.getD 11 default).1 (survB.getD 10 default).1 (survM.getD 11 default).2.2
      (survB.getD 10 default).2.2 CM_11_10 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 10 default).2.2 CM_11_10 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_10, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_11_10_0
  · exact VM_11_10_1

end P20.E138
