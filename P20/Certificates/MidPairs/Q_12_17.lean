module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_12_32_0 : PEnt := ([0, 2, 3, 1, 4], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_32_0 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 32 default).2.2
    EM_12_32_0.1 true (samePerms.contains EM_12_32_0.1) EM_12_32_0.2.1 EM_12_32_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_32_1 : PEnt := ([0, 3, 2, 1, 4], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_32_1 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 32 default).2.2
    EM_12_32_1.1 true (samePerms.contains EM_12_32_1.1) EM_12_32_1.2.1 EM_12_32_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_32_2 : PEnt := ([0, 3, 2, 4, 1], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_32_2 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 32 default).2.2
    EM_12_32_2.1 true (samePerms.contains EM_12_32_2.1) EM_12_32_2.2.1 EM_12_32_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_32_3 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 3 [0, 1] (some (4, 2, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_32_3 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 32 default).2.2
    EM_12_32_3.1 true (samePerms.contains EM_12_32_3.1) EM_12_32_3.2.1 EM_12_32_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_32_4 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_32_4 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 32 default).2.2
    EM_12_32_4.1 true (samePerms.contains EM_12_32_4.1) EM_12_32_4.2.1 EM_12_32_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_32_5 : PEnt := ([3, 0, 2, 1, 4], none,
  [.signedAdd 12 [0, 1] none 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 1] (some (4, 2, 3)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 14 [0, 1] (some (0, 4, 3)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 21 [0, 2] (some (0, 3, 2)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 12 [0, 3] (some (2, 4, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 12]]⟩⟩])
theorem VM_12_32_5 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 32 default).2.2
    EM_12_32_5.1 true (samePerms.contains EM_12_32_5.1) EM_12_32_5.2.1 EM_12_32_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_32_6 : PEnt := ([4, 2, 0, 3, 1], none,
  [.signedAdd 12 [0, 1] (some (3, 2, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 16 [0, 1] (some (0, 1, 3)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 20 [0, 1] (some (0, 2, 2)) 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 2] none 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 2 [0, 5] (some (4, 1, 0)) 3 2 ⟨⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 65, [[]]⟩],
    .signedAdd 14 [0, 5] (some (4, 3, 3)) 3 7 ⟨⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 16 [0, 7] (some (0, 1, 3)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [6]]⟩⟩ [⟨(some 1), 4, 65, [[]]⟩],
    .signedAdd 20 [0, 7] (some (0, 2, 2)) 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [5]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨(some 1), 4, 65, [[]]⟩],
    .signedAdd 2 [0, 11] (some (4, 1, 0)) 3 2 ⟨⟨[0, 1], [[], [7]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 65, [[]]⟩],
    .signedAdd 14 [0, 11] (some (4, 3, 3)) 3 7 ⟨⟨[0, 1], [[], [7]]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 64, [[]]⟩],
    .signedAdd 16 [0, 13] (some (2, 1, 0)) 2 8 ⟨⟨[0, 1], [[], [9]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [9]]⟩, ⟨(some 1), 6, 66, [[]]⟩],
    .signedAdd 12 [0, 14] (some (2, 1, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], [9]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 7, 65, [[]]⟩],
    .signedAdd 2 [0, 18] (some (0, 1, 3)) 3 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [13]]⟩⟩ [⟨(some 1), 9, 65, [[]]⟩],
    .signedAdd 20 [0, 18] (some (0, 3, 0)) 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [12]]⟩, ⟨[], []⟩⟩ [⟨(some 1), 7, 65, [[]]⟩],
    .signedAdd 18 [1, 2] (some (1, 3, 2)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[1, 0], [[], [21]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[1], []]⟩, ⟨(some 0), 2, 65, [[]]⟩],
    .signedAdd 7 [1, 3] none 2 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[1], [4, 16, 19]]⟩⟩ [⟨(some 0), 2, 64, [[]]⟩],
    .signedAdd 15 [1, 3] (some (1, 2, 3)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[1], [4, 12]]⟩⟩ [⟨(some 0), 2, 63, [[]]⟩],
    .signedEnd 2 [1, 12] (some (0, 2, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [7]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[1, 0], [[], [15]]⟩, ⟨[0, 1], [[1], []]⟩⟩])
theorem VM_12_32_6 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 32 default).2.2
    EM_12_32_6.1 true (samePerms.contains EM_12_32_6.1) EM_12_32_6.2.1 EM_12_32_6.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_12_32 : List PEnt := [EM_12_32_0, EM_12_32_1, EM_12_32_2, EM_12_32_3, EM_12_32_4, EM_12_32_5, EM_12_32_6]

theorem CM_12_32_ok : covM (Nat.blt 32 survO.length) (survM.getD 12 default).1 (survB.getD 32 default).1 (survM.getD 12 default).2.2
      (survB.getD 32 default).2.2 CM_12_32 = true ∧
    ValidM (survM.getD 12 default).2.2 (survB.getD 32 default).2.2 CM_12_32 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_12_32, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_12_32_0
  · exact VM_12_32_1
  · exact VM_12_32_2
  · exact VM_12_32_3
  · exact VM_12_32_4
  · exact VM_12_32_5
  · exact VM_12_32_6

def EM_12_33_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 3 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_33_0 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 33 default).2.2
    EM_12_33_0.1 true (samePerms.contains EM_12_33_0.1) EM_12_33_0.2.1 EM_12_33_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_33_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 3 [0, 1] (some (4, 2, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_33_1 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 33 default).2.2
    EM_12_33_1.1 true (samePerms.contains EM_12_33_1.1) EM_12_33_1.2.1 EM_12_33_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_12_33 : List PEnt := [EM_12_33_0, EM_12_33_1]

theorem CM_12_33_ok : covM (Nat.blt 33 survO.length) (survM.getD 12 default).1 (survB.getD 33 default).1 (survM.getD 12 default).2.2
      (survB.getD 33 default).2.2 CM_12_33 = true ∧
    ValidM (survM.getD 12 default).2.2 (survB.getD 33 default).2.2 CM_12_33 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_12_33, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_12_33_0
  · exact VM_12_33_1

def EM_12_34_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 3 [0, 1] (some (4, 2, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_34_0 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 34 default).2.2
    EM_12_34_0.1 true (samePerms.contains EM_12_34_0.1) EM_12_34_0.2.1 EM_12_34_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_34_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 3 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_34_1 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 34 default).2.2
    EM_12_34_1.1 true (samePerms.contains EM_12_34_1.1) EM_12_34_1.2.1 EM_12_34_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_12_34 : List PEnt := [EM_12_34_0, EM_12_34_1]

theorem CM_12_34_ok : covM (Nat.blt 34 survO.length) (survM.getD 12 default).1 (survB.getD 34 default).1 (survM.getD 12 default).2.2
      (survB.getD 34 default).2.2 CM_12_34 = true ∧
    ValidM (survM.getD 12 default).2.2 (survB.getD 34 default).2.2 CM_12_34 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_12_34, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_12_34_0
  · exact VM_12_34_1

end P20.E138
