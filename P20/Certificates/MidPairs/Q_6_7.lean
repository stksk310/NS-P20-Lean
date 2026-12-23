module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_6_12_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 4 [0, 1] (some (0, 3, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_6_12_0 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 12 default).2.2
    EM_6_12_0.1 true (samePerms.contains EM_6_12_0.1) EM_6_12_0.2.1 EM_6_12_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_12_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_12_1 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 12 default).2.2
    EM_6_12_1.1 true (samePerms.contains EM_6_12_1.1) EM_6_12_1.2.1 EM_6_12_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_12_2 : PEnt := ([4, 2, 0, 1, 3], none,
  [.signedAdd 12 [0, 1] (some (3, 1, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 17 [0, 1] none 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 17 [0, 1] (some (2, 3, 2)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 14 [0, 2] (some (0, 4, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 10]]⟩⟩])
theorem VM_6_12_2 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 12 default).2.2
    EM_6_12_2.1 true (samePerms.contains EM_6_12_2.1) EM_6_12_2.2.1 EM_6_12_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_6_12 : List PEnt := [EM_6_12_0, EM_6_12_1, EM_6_12_2]

theorem CM_6_12_ok : covM (Nat.blt 12 survO.length) (survM.getD 6 default).1 (survB.getD 12 default).1 (survM.getD 6 default).2.2
      (survB.getD 12 default).2.2 CM_6_12 = true ∧
    ValidM (survM.getD 6 default).2.2 (survB.getD 12 default).2.2 CM_6_12 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_6_12, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_6_12_0
  · exact VM_6_12_1
  · exact VM_6_12_2

def EM_6_13_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 4 [0, 1] (some (0, 3, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_6_13_0 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 13 default).2.2
    EM_6_13_0.1 true (samePerms.contains EM_6_13_0.1) EM_6_13_0.2.1 EM_6_13_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_13_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_13_1 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 13 default).2.2
    EM_6_13_1.1 true (samePerms.contains EM_6_13_1.1) EM_6_13_1.2.1 EM_6_13_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_13_2 : PEnt := ([4, 2, 0, 1, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_13_2 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 13 default).2.2
    EM_6_13_2.1 true (samePerms.contains EM_6_13_2.1) EM_6_13_2.2.1 EM_6_13_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_6_13 : List PEnt := [EM_6_13_0, EM_6_13_1, EM_6_13_2]

theorem CM_6_13_ok : covM (Nat.blt 13 survO.length) (survM.getD 6 default).1 (survB.getD 13 default).1 (survM.getD 6 default).2.2
      (survB.getD 13 default).2.2 CM_6_13 = true ∧
    ValidM (survM.getD 6 default).2.2 (survB.getD 13 default).2.2 CM_6_13 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_6_13, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_6_13_0
  · exact VM_6_13_1
  · exact VM_6_13_2

def EM_6_14_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 4 [0, 1] (some (0, 3, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_6_14_0 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 14 default).2.2
    EM_6_14_0.1 true (samePerms.contains EM_6_14_0.1) EM_6_14_0.2.1 EM_6_14_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_14_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_14_1 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 14 default).2.2
    EM_6_14_1.1 true (samePerms.contains EM_6_14_1.1) EM_6_14_1.2.1 EM_6_14_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_14_2 : PEnt := ([4, 2, 0, 1, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_14_2 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 14 default).2.2
    EM_6_14_2.1 true (samePerms.contains EM_6_14_2.1) EM_6_14_2.2.1 EM_6_14_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_6_14 : List PEnt := [EM_6_14_0, EM_6_14_1, EM_6_14_2]

theorem CM_6_14_ok : covM (Nat.blt 14 survO.length) (survM.getD 6 default).1 (survB.getD 14 default).1 (survM.getD 6 default).2.2
      (survB.getD 14 default).2.2 CM_6_14 = true ∧
    ValidM (survM.getD 6 default).2.2 (survB.getD 14 default).2.2 CM_6_14 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_6_14, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_6_14_0
  · exact VM_6_14_1
  · exact VM_6_14_2

def EM_6_15_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 4 [0, 1] (some (0, 3, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_6_15_0 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 15 default).2.2
    EM_6_15_0.1 true (samePerms.contains EM_6_15_0.1) EM_6_15_0.2.1 EM_6_15_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_15_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_15_1 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 15 default).2.2
    EM_6_15_1.1 true (samePerms.contains EM_6_15_1.1) EM_6_15_1.2.1 EM_6_15_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_15_2 : PEnt := ([4, 2, 0, 1, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_15_2 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 15 default).2.2
    EM_6_15_2.1 true (samePerms.contains EM_6_15_2.1) EM_6_15_2.2.1 EM_6_15_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_6_15 : List PEnt := [EM_6_15_0, EM_6_15_1, EM_6_15_2]

theorem CM_6_15_ok : covM (Nat.blt 15 survO.length) (survM.getD 6 default).1 (survB.getD 15 default).1 (survM.getD 6 default).2.2
      (survB.getD 15 default).2.2 CM_6_15 = true ∧
    ValidM (survM.getD 6 default).2.2 (survB.getD 15 default).2.2 CM_6_15 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_6_15, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_6_15_0
  · exact VM_6_15_1
  · exact VM_6_15_2

end P20.E138
