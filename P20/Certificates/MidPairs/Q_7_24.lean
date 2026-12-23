module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_7_71_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [12, 10]])
theorem VM_7_71_0 : checkPairCase (survM.getD 7 default).2.2 (survB.getD 71 default).2.2
    EM_7_71_0.1 true (samePerms.contains EM_7_71_0.1) EM_7_71_0.2.1 EM_7_71_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_7_71_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 4, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_7_71_1 : checkPairCase (survM.getD 7 default).2.2 (survB.getD 71 default).2.2
    EM_7_71_1.1 true (samePerms.contains EM_7_71_1.1) EM_7_71_1.2.1 EM_7_71_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_7_71 : List PEnt := [EM_7_71_0, EM_7_71_1]

theorem CM_7_71_ok : covM (Nat.blt 71 survO.length) (survM.getD 7 default).1 (survB.getD 71 default).1 (survM.getD 7 default).2.2
      (survB.getD 71 default).2.2 CM_7_71 = true ∧
    ValidM (survM.getD 7 default).2.2 (survB.getD 71 default).2.2 CM_7_71 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_7_71, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_7_71_0
  · exact VM_7_71_1

def EM_7_72_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 4, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_7_72_0 : checkPairCase (survM.getD 7 default).2.2 (survB.getD 72 default).2.2
    EM_7_72_0.1 true (samePerms.contains EM_7_72_0.1) EM_7_72_0.2.1 EM_7_72_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_7_72_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [12, 10]])
theorem VM_7_72_1 : checkPairCase (survM.getD 7 default).2.2 (survB.getD 72 default).2.2
    EM_7_72_1.1 true (samePerms.contains EM_7_72_1.1) EM_7_72_1.2.1 EM_7_72_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_7_72 : List PEnt := [EM_7_72_0, EM_7_72_1]

theorem CM_7_72_ok : covM (Nat.blt 72 survO.length) (survM.getD 7 default).1 (survB.getD 72 default).1 (survM.getD 7 default).2.2
      (survB.getD 72 default).2.2 CM_7_72 = true ∧
    ValidM (survM.getD 7 default).2.2 (survB.getD 72 default).2.2 CM_7_72 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_7_72, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_7_72_0
  · exact VM_7_72_1

end P20.E138
