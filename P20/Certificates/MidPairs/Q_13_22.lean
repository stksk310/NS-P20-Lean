module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_13_70_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 16 [0, 1] (some (2, 1, 0)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 21 [0, 1] (some (0, 2, 2)) 2 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 13], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 3 [0, 2] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [2]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 15 [0, 2] (some (2, 3, 0)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 11], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [2]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 4] (some (3, 0, 2)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_13_70_0 : checkPairCase (survM.getD 13 default).2.2 (survB.getD 70 default).2.2
    EM_13_70_0.1 true (samePerms.contains EM_13_70_0.1) EM_13_70_0.2.1 EM_13_70_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_13_70_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 6 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_13_70_1 : checkPairCase (survM.getD 13 default).2.2 (survB.getD 70 default).2.2
    EM_13_70_1.1 true (samePerms.contains EM_13_70_1.1) EM_13_70_1.2.1 EM_13_70_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_13_70 : List PEnt := [EM_13_70_0, EM_13_70_1]

theorem CM_13_70_ok : covM (Nat.blt 70 survO.length) (survM.getD 13 default).1 (survB.getD 70 default).1 (survM.getD 13 default).2.2
      (survB.getD 70 default).2.2 CM_13_70 = true ∧
    ValidM (survM.getD 13 default).2.2 (survB.getD 70 default).2.2 CM_13_70 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_13_70, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_13_70_0
  · exact VM_13_70_1

def EM_13_71_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [16, 14]])
theorem VM_13_71_0 : checkPairCase (survM.getD 13 default).2.2 (survB.getD 71 default).2.2
    EM_13_71_0.1 true (samePerms.contains EM_13_71_0.1) EM_13_71_0.2.1 EM_13_71_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_13_71_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_13_71_1 : checkPairCase (survM.getD 13 default).2.2 (survB.getD 71 default).2.2
    EM_13_71_1.1 true (samePerms.contains EM_13_71_1.1) EM_13_71_1.2.1 EM_13_71_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_13_71 : List PEnt := [EM_13_71_0, EM_13_71_1]

theorem CM_13_71_ok : covM (Nat.blt 71 survO.length) (survM.getD 13 default).1 (survB.getD 71 default).1 (survM.getD 13 default).2.2
      (survB.getD 71 default).2.2 CM_13_71 = true ∧
    ValidM (survM.getD 13 default).2.2 (survB.getD 71 default).2.2 CM_13_71 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_13_71, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_13_71_0
  · exact VM_13_71_1

def EM_13_72_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_13_72_0 : checkPairCase (survM.getD 13 default).2.2 (survB.getD 72 default).2.2
    EM_13_72_0.1 true (samePerms.contains EM_13_72_0.1) EM_13_72_0.2.1 EM_13_72_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_13_72_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [16, 14]])
theorem VM_13_72_1 : checkPairCase (survM.getD 13 default).2.2 (survB.getD 72 default).2.2
    EM_13_72_1.1 true (samePerms.contains EM_13_72_1.1) EM_13_72_1.2.1 EM_13_72_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_13_72 : List PEnt := [EM_13_72_0, EM_13_72_1]

theorem CM_13_72_ok : covM (Nat.blt 72 survO.length) (survM.getD 13 default).1 (survB.getD 72 default).1 (survM.getD 13 default).2.2
      (survB.getD 72 default).2.2 CM_13_72 = true ∧
    ValidM (survM.getD 13 default).2.2 (survB.getD 72 default).2.2 CM_13_72 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_13_72, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_13_72_0
  · exact VM_13_72_1

end P20.E138
