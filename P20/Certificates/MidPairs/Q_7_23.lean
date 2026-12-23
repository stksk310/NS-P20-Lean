module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_7_65_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [10, 8]])
theorem VM_7_65_0 : checkPairCase (survM.getD 7 default).2.2 (survB.getD 65 default).2.2
    EM_7_65_0.1 true (samePerms.contains EM_7_65_0.1) EM_7_65_0.2.1 EM_7_65_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_7_65_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [10, 8]])
theorem VM_7_65_1 : checkPairCase (survM.getD 7 default).2.2 (survB.getD 65 default).2.2
    EM_7_65_1.1 true (samePerms.contains EM_7_65_1.1) EM_7_65_1.2.1 EM_7_65_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_7_65 : List PEnt := [EM_7_65_0, EM_7_65_1]

theorem CM_7_65_ok : covM (Nat.blt 65 survO.length) (survM.getD 7 default).1 (survB.getD 65 default).1 (survM.getD 7 default).2.2
      (survB.getD 65 default).2.2 CM_7_65 = true ∧
    ValidM (survM.getD 7 default).2.2 (survB.getD 65 default).2.2 CM_7_65 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_7_65, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_7_65_0
  · exact VM_7_65_1

def EM_7_66_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [14, 12]])
theorem VM_7_66_0 : checkPairCase (survM.getD 7 default).2.2 (survB.getD 66 default).2.2
    EM_7_66_0.1 true (samePerms.contains EM_7_66_0.1) EM_7_66_0.2.1 EM_7_66_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_7_66_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [14, 12]])
theorem VM_7_66_1 : checkPairCase (survM.getD 7 default).2.2 (survB.getD 66 default).2.2
    EM_7_66_1.1 true (samePerms.contains EM_7_66_1.1) EM_7_66_1.2.1 EM_7_66_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_7_66 : List PEnt := [EM_7_66_0, EM_7_66_1]

theorem CM_7_66_ok : covM (Nat.blt 66 survO.length) (survM.getD 7 default).1 (survB.getD 66 default).1 (survM.getD 7 default).2.2
      (survB.getD 66 default).2.2 CM_7_66 = true ∧
    ValidM (survM.getD 7 default).2.2 (survB.getD 66 default).2.2 CM_7_66 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_7_66, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_7_66_0
  · exact VM_7_66_1

def EM_7_67_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 6 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 11 [0, 1] (some (0, 2, 0)) 3 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 4 [0, 3] (some (3, 1, 0)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 6 [0, 3] (some (3, 0, 2)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_7_67_0 : checkPairCase (survM.getD 7 default).2.2 (survB.getD 67 default).2.2
    EM_7_67_0.1 true (samePerms.contains EM_7_67_0.1) EM_7_67_0.2.1 EM_7_67_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_7_67_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 4, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 6 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_7_67_1 : checkPairCase (survM.getD 7 default).2.2 (survB.getD 67 default).2.2
    EM_7_67_1.1 true (samePerms.contains EM_7_67_1.1) EM_7_67_1.2.1 EM_7_67_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_7_67 : List PEnt := [EM_7_67_0, EM_7_67_1]

theorem CM_7_67_ok : covM (Nat.blt 67 survO.length) (survM.getD 7 default).1 (survB.getD 67 default).1 (survM.getD 7 default).2.2
      (survB.getD 67 default).2.2 CM_7_67 = true ∧
    ValidM (survM.getD 7 default).2.2 (survB.getD 67 default).2.2 CM_7_67 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_7_67, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_7_67_0
  · exact VM_7_67_1

def EM_7_68_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [10, 8]])
theorem VM_7_68_0 : checkPairCase (survM.getD 7 default).2.2 (survB.getD 68 default).2.2
    EM_7_68_0.1 true (samePerms.contains EM_7_68_0.1) EM_7_68_0.2.1 EM_7_68_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_7_68_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [10, 8]])
theorem VM_7_68_1 : checkPairCase (survM.getD 7 default).2.2 (survB.getD 68 default).2.2
    EM_7_68_1.1 true (samePerms.contains EM_7_68_1.1) EM_7_68_1.2.1 EM_7_68_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_7_68 : List PEnt := [EM_7_68_0, EM_7_68_1]

theorem CM_7_68_ok : covM (Nat.blt 68 survO.length) (survM.getD 7 default).1 (survB.getD 68 default).1 (survM.getD 7 default).2.2
      (survB.getD 68 default).2.2 CM_7_68 = true ∧
    ValidM (survM.getD 7 default).2.2 (survB.getD 68 default).2.2 CM_7_68 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_7_68, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_7_68_0
  · exact VM_7_68_1

def EM_7_69_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [14, 12]])
theorem VM_7_69_0 : checkPairCase (survM.getD 7 default).2.2 (survB.getD 69 default).2.2
    EM_7_69_0.1 true (samePerms.contains EM_7_69_0.1) EM_7_69_0.2.1 EM_7_69_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_7_69_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [16, 14]])
theorem VM_7_69_1 : checkPairCase (survM.getD 7 default).2.2 (survB.getD 69 default).2.2
    EM_7_69_1.1 true (samePerms.contains EM_7_69_1.1) EM_7_69_1.2.1 EM_7_69_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_7_69 : List PEnt := [EM_7_69_0, EM_7_69_1]

theorem CM_7_69_ok : covM (Nat.blt 69 survO.length) (survM.getD 7 default).1 (survB.getD 69 default).1 (survM.getD 7 default).2.2
      (survB.getD 69 default).2.2 CM_7_69 = true ∧
    ValidM (survM.getD 7 default).2.2 (survB.getD 69 default).2.2 CM_7_69 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_7_69, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_7_69_0
  · exact VM_7_69_1

def EM_7_70_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 11 [0, 1] (some (0, 2, 0)) 3 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 21 [0, 1] (some (0, 2, 2)) 2 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 4 [0, 3] (some (3, 1, 0)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 6 [0, 3] (some (3, 0, 2)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_7_70_0 : checkPairCase (survM.getD 7 default).2.2 (survB.getD 70 default).2.2
    EM_7_70_0.1 true (samePerms.contains EM_7_70_0.1) EM_7_70_0.2.1 EM_7_70_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_7_70_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 4, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_7_70_1 : checkPairCase (survM.getD 7 default).2.2 (survB.getD 70 default).2.2
    EM_7_70_1.1 true (samePerms.contains EM_7_70_1.1) EM_7_70_1.2.1 EM_7_70_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_7_70 : List PEnt := [EM_7_70_0, EM_7_70_1]

theorem CM_7_70_ok : covM (Nat.blt 70 survO.length) (survM.getD 7 default).1 (survB.getD 70 default).1 (survM.getD 7 default).2.2
      (survB.getD 70 default).2.2 CM_7_70 = true ∧
    ValidM (survM.getD 7 default).2.2 (survB.getD 70 default).2.2 CM_7_70 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_7_70, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_7_70_0
  · exact VM_7_70_1

end P20.E138
