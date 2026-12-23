module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_2_67_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 2, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 5 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 13 [0, 1] (some (4, 3, 0)) 4 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 5 [0, 3] (some (3, 0, 3)) 0 0 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 13 [0, 3] (some (2, 0, 0)) 4 5 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 5 [0, 4] (some (4, 0, 2)) ⟨⟨[0, 1], [[], [2]]⟩, ⟨[0, 1], [[2, 8], [4]]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_67_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 67 default).2.2
    EM_2_67_0.1 true (samePerms.contains EM_2_67_0.1) EM_2_67_0.2.1 EM_2_67_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_67_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 5 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_67_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 67 default).2.2
    EM_2_67_1.1 true (samePerms.contains EM_2_67_1.1) EM_2_67_1.2.1 EM_2_67_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_67 : List PEnt := [EM_2_67_0, EM_2_67_1]

theorem CM_2_67_ok : covM (Nat.blt 67 survO.length) (survM.getD 2 default).1 (survB.getD 67 default).1 (survM.getD 2 default).2.2
      (survB.getD 67 default).2.2 CM_2_67 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 67 default).2.2 CM_2_67 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_67, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_2_67_0
  · exact VM_2_67_1

def EM_2_68_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [14, 12]])
theorem VM_2_68_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 68 default).2.2
    EM_2_68_0.1 true (samePerms.contains EM_2_68_0.1) EM_2_68_0.2.1 EM_2_68_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_68_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [14, 12]])
theorem VM_2_68_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 68 default).2.2
    EM_2_68_1.1 true (samePerms.contains EM_2_68_1.1) EM_2_68_1.2.1 EM_2_68_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_68 : List PEnt := [EM_2_68_0, EM_2_68_1]

theorem CM_2_68_ok : covM (Nat.blt 68 survO.length) (survM.getD 2 default).1 (survB.getD 68 default).1 (survM.getD 2 default).2.2
      (survB.getD 68 default).2.2 CM_2_68 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 68 default).2.2 CM_2_68 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_68, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_2_68_0
  · exact VM_2_68_1

def EM_2_69_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [20, 18]])
theorem VM_2_69_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 69 default).2.2
    EM_2_69_0.1 true (samePerms.contains EM_2_69_0.1) EM_2_69_0.2.1 EM_2_69_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_69_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [18, 16]])
theorem VM_2_69_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 69 default).2.2
    EM_2_69_1.1 true (samePerms.contains EM_2_69_1.1) EM_2_69_1.2.1 EM_2_69_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_69 : List PEnt := [EM_2_69_0, EM_2_69_1]

theorem CM_2_69_ok : covM (Nat.blt 69 survO.length) (survM.getD 2 default).1 (survB.getD 69 default).1 (survM.getD 2 default).2.2
      (survB.getD 69 default).2.2 CM_2_69 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 69 default).2.2 CM_2_69 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_69, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_2_69_0
  · exact VM_2_69_1

def EM_2_70_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 2, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 13 [0, 1] (some (4, 3, 0)) 4 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 19 [0, 1] (some (0, 2, 2)) 2 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 17], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 5 [0, 3] (some (3, 0, 3)) 0 0 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 13 [0, 3] (some (2, 0, 0)) 4 5 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 5 [0, 4] (some (4, 0, 2)) ⟨⟨[0, 1], [[], [2]]⟩, ⟨[0, 1], [[2, 8], [4]]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_70_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 70 default).2.2
    EM_2_70_0.1 true (samePerms.contains EM_2_70_0.1) EM_2_70_0.2.1 EM_2_70_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_70_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_70_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 70 default).2.2
    EM_2_70_1.1 true (samePerms.contains EM_2_70_1.1) EM_2_70_1.2.1 EM_2_70_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_70 : List PEnt := [EM_2_70_0, EM_2_70_1]

theorem CM_2_70_ok : covM (Nat.blt 70 survO.length) (survM.getD 2 default).1 (survB.getD 70 default).1 (survM.getD 2 default).2.2
      (survB.getD 70 default).2.2 CM_2_70 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 70 default).2.2 CM_2_70 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_70, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_2_70_0
  · exact VM_2_70_1

def EM_2_71_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_71_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 71 default).2.2
    EM_2_71_0.1 true (samePerms.contains EM_2_71_0.1) EM_2_71_0.2.1 EM_2_71_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_71_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [16, 14]])
theorem VM_2_71_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 71 default).2.2
    EM_2_71_1.1 true (samePerms.contains EM_2_71_1.1) EM_2_71_1.2.1 EM_2_71_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_71 : List PEnt := [EM_2_71_0, EM_2_71_1]

theorem CM_2_71_ok : covM (Nat.blt 71 survO.length) (survM.getD 2 default).1 (survB.getD 71 default).1 (survM.getD 2 default).2.2
      (survB.getD 71 default).2.2 CM_2_71 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 71 default).2.2 CM_2_71 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_71, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_2_71_0
  · exact VM_2_71_1

def EM_2_72_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [16, 14]])
theorem VM_2_72_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 72 default).2.2
    EM_2_72_0.1 true (samePerms.contains EM_2_72_0.1) EM_2_72_0.2.1 EM_2_72_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_72_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 2, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_72_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 72 default).2.2
    EM_2_72_1.1 true (samePerms.contains EM_2_72_1.1) EM_2_72_1.2.1 EM_2_72_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_72 : List PEnt := [EM_2_72_0, EM_2_72_1]

theorem CM_2_72_ok : covM (Nat.blt 72 survO.length) (survM.getD 2 default).1 (survB.getD 72 default).1 (survM.getD 2 default).2.2
      (survB.getD 72 default).2.2 CM_2_72 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 72 default).2.2 CM_2_72 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_72, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_2_72_0
  · exact VM_2_72_1

end P20.E138
