module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_14_16_0 : PEnt := ([1, 0, 2, 4, 3], none,
  [.signedAdd 12 [0, 1] none 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 21 [0, 1] (some (0, 2, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 12 [0, 2] none 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨(some 1), 3, 65, [[]]⟩],
    .signedAdd 12 [0, 2] (some (4, 3, 3)) 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [3]]⟩, ⟨(some 1), 3, 66, [[]]⟩],
    .signedAdd 16 [0, 2] (some (0, 1, 3)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [3]]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 12 [0, 3] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [6, 16]]⟩⟩])
theorem VM_14_16_0 : checkPairCase (survM.getD 14 default).2.2 (survB.getD 16 default).2.2
    EM_14_16_0.1 true (samePerms.contains EM_14_16_0.1) EM_14_16_0.2.1 EM_14_16_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_14_16_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 3 [0, 1] (some (4, 1, 2)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_14_16_1 : checkPairCase (survM.getD 14 default).2.2 (survB.getD 16 default).2.2
    EM_14_16_1.1 true (samePerms.contains EM_14_16_1.1) EM_14_16_1.2.1 EM_14_16_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_14_16_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 3 [0, 1] (some (4, 1, 2)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_14_16_2 : checkPairCase (survM.getD 14 default).2.2 (survB.getD 16 default).2.2
    EM_14_16_2.1 true (samePerms.contains EM_14_16_2.1) EM_14_16_2.2.1 EM_14_16_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_14_16 : List PEnt := [EM_14_16_0, EM_14_16_1, EM_14_16_2]

theorem CM_14_16_ok : covM (Nat.blt 16 survO.length) (survM.getD 14 default).1 (survB.getD 16 default).1 (survM.getD 14 default).2.2
      (survB.getD 16 default).2.2 CM_14_16 = true ∧
    ValidM (survM.getD 14 default).2.2 (survB.getD 16 default).2.2 CM_14_16 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_14_16, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_14_16_0
  · exact VM_14_16_1
  · exact VM_14_16_2

def EM_14_17_0 : PEnt := ([1, 0, 2, 4, 3], none,
  [.signedAdd 12 [0, 1] none 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 22 [0, 1] (some (0, 2, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 12 [0, 2] none 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨(some 1), 3, 65, [[]]⟩],
    .signedAdd 12 [0, 2] (some (4, 3, 3)) 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [3]]⟩, ⟨(some 1), 3, 66, [[]]⟩],
    .signedAdd 16 [0, 2] (some (0, 1, 3)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [3]]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 12 [0, 3] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [6, 16]]⟩⟩])
theorem VM_14_17_0 : checkPairCase (survM.getD 14 default).2.2 (survB.getD 17 default).2.2
    EM_14_17_0.1 true (samePerms.contains EM_14_17_0.1) EM_14_17_0.2.1 EM_14_17_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_14_17_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 3 [0, 1] (some (4, 1, 2)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_14_17_1 : checkPairCase (survM.getD 14 default).2.2 (survB.getD 17 default).2.2
    EM_14_17_1.1 true (samePerms.contains EM_14_17_1.1) EM_14_17_1.2.1 EM_14_17_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_14_17_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 3 [0, 1] (some (4, 1, 2)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_14_17_2 : checkPairCase (survM.getD 14 default).2.2 (survB.getD 17 default).2.2
    EM_14_17_2.1 true (samePerms.contains EM_14_17_2.1) EM_14_17_2.2.1 EM_14_17_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_14_17 : List PEnt := [EM_14_17_0, EM_14_17_1, EM_14_17_2]

theorem CM_14_17_ok : covM (Nat.blt 17 survO.length) (survM.getD 14 default).1 (survB.getD 17 default).1 (survM.getD 14 default).2.2
      (survB.getD 17 default).2.2 CM_14_17 = true ∧
    ValidM (survM.getD 14 default).2.2 (survB.getD 17 default).2.2 CM_14_17 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_14_17, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_14_17_0
  · exact VM_14_17_1
  · exact VM_14_17_2

def EM_14_18_0 : PEnt := ([1, 0, 2, 4, 3], none,
  [.signedAdd 12 [0, 1] none 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 22 [0, 1] (some (0, 2, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 12 [0, 2] none 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨(some 1), 3, 65, [[]]⟩],
    .signedAdd 12 [0, 2] (some (4, 3, 3)) 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [3]]⟩, ⟨(some 1), 3, 66, [[]]⟩],
    .signedAdd 16 [0, 2] (some (0, 1, 3)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [3]]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 12 [0, 3] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [6, 16]]⟩⟩])
theorem VM_14_18_0 : checkPairCase (survM.getD 14 default).2.2 (survB.getD 18 default).2.2
    EM_14_18_0.1 true (samePerms.contains EM_14_18_0.1) EM_14_18_0.2.1 EM_14_18_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_14_18_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [25, 23]])
theorem VM_14_18_1 : checkPairCase (survM.getD 14 default).2.2 (survB.getD 18 default).2.2
    EM_14_18_1.1 true (samePerms.contains EM_14_18_1.1) EM_14_18_1.2.1 EM_14_18_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_14_18_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 3 [0, 1] (some (4, 1, 2)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_14_18_2 : checkPairCase (survM.getD 14 default).2.2 (survB.getD 18 default).2.2
    EM_14_18_2.1 true (samePerms.contains EM_14_18_2.1) EM_14_18_2.2.1 EM_14_18_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_14_18 : List PEnt := [EM_14_18_0, EM_14_18_1, EM_14_18_2]

theorem CM_14_18_ok : covM (Nat.blt 18 survO.length) (survM.getD 14 default).1 (survB.getD 18 default).1 (survM.getD 14 default).2.2
      (survB.getD 18 default).2.2 CM_14_18 = true ∧
    ValidM (survM.getD 14 default).2.2 (survB.getD 18 default).2.2 CM_14_18 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_14_18, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_14_18_0
  · exact VM_14_18_1
  · exact VM_14_18_2

end P20.E138
