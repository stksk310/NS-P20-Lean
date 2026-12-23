module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_0_14_0 : PEnt := ([0, 2, 4, 1, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_14_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 14 default).2.2
    EM_0_14_0.1 true (samePerms.contains EM_0_14_0.1) EM_0_14_0.2.1 EM_0_14_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_14_1 : PEnt := ([2, 0, 4, 1, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_14_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 14 default).2.2
    EM_0_14_1.1 true (samePerms.contains EM_0_14_1.1) EM_0_14_1.2.1 EM_0_14_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_14_2 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 12 [0, 1] (some (2, 0, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_0_14_2 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 14 default).2.2
    EM_0_14_2.1 true (samePerms.contains EM_0_14_2.1) EM_0_14_2.2.1 EM_0_14_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_14_3 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_14_3 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 14 default).2.2
    EM_0_14_3.1 true (samePerms.contains EM_0_14_3.1) EM_0_14_3.2.1 EM_0_14_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_14_4 : PEnt := ([3, 2, 4, 1, 0], none,
  [.signedAdd 8 [0, 2] (some (0, 3, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 14 [0, 2] (some (0, 1, 3)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 18], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 9 [0, 3] none 0 4 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 14], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 19 [0, 3] (some (3, 0, 2)) 0 8 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 20], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 19 [0, 3] (some (3, 1, 2)) 0 8 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 20], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 20 [0, 3] (some (4, 1, 2)) 4 6 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 22], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 3 [0, 4] (some (4, 1, 0)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 15 [0, 4] (some (4, 3, 3)) 2 4 ⟨⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 21 [0, 4] none 2 7 ⟨⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[2, 24], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 2 [0, 8] (some (0, 3, 0)) 3 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], [11]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 3 [0, 9] none 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], [13]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 3 [0, 10] (some (4, 1, 0)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 64, [[]]⟩],
    .signedAdd 15 [0, 10] (some (4, 3, 3)) 2 4 ⟨⟨[0, 1], [[], [7]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 65, [[]]⟩],
    .signedAdd 21 [0, 10] none 2 7 ⟨⟨[0, 1], [[], [7]]⟩, ⟨[0, 1], [[2, 24], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 65, [[]]⟩],
    .signedAdd 2 [0, 13] (some (3, 0, 2)) 3 2 ⟨⟨[0, 1], [[], [9]]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 3 [0, 13] none 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [9]]⟩, ⟨(some 1), 6, 64, [[]]⟩],
    .signedAdd 4 [0, 13] (some (2, 4, 2)) 2 2 ⟨⟨[1, 0], [[], [10, 4]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 10 [0, 13] (some (2, 4, 2)) 2 3 ⟨⟨[1, 0], [[], [10, 8]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 16 [0, 13] (some (2, 4, 0)) 2 5 ⟨⟨[1, 0], [[], [10, 13]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 2 [0, 18] (some (0, 4, 3)) 3 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [9]]⟩⟩ [⟨(some 1), 9, 65, [[]]⟩],
    .signedAdd 5 [0, 18] (some (0, 1, 3)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [9]]⟩⟩ [⟨(some 1), 9, 65, [[]]⟩],
    .signedAdd 20 [0, 18] (some (0, 3, 0)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 22], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [12]]⟩, ⟨[], []⟩⟩ [⟨(some 1), 5, 65, [[]]⟩],
    .signedAdd 5 [1, 2] (some (2, 4, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[1], []]⟩⟩ [⟨none, 0, 67, [[], [17]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 8 [1, 2] none 1 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [16]]⟩, ⟨[0, 1], [[1], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedEnd 18 [1, 2] (some (2, 4, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [18]]⟩, ⟨[0, 1], [[2, 10], []]⟩⟩])
theorem VM_0_14_4 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 14 default).2.2
    EM_0_14_4.1 true (samePerms.contains EM_0_14_4.1) EM_0_14_4.2.1 EM_0_14_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_14_5 : PEnt := ([4, 2, 0, 1, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_14_5 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 14 default).2.2
    EM_0_14_5.1 true (samePerms.contains EM_0_14_5.1) EM_0_14_5.2.1 EM_0_14_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_14 : List PEnt := [EM_0_14_0, EM_0_14_1, EM_0_14_2, EM_0_14_3, EM_0_14_4, EM_0_14_5]

theorem CM_0_14_ok : covM (Nat.blt 14 survO.length) (survM.getD 0 default).1 (survB.getD 14 default).1 (survM.getD 0 default).2.2
      (survB.getD 14 default).2.2 CM_0_14 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 14 default).2.2 CM_0_14 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_14, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_0_14_0
  · exact VM_0_14_1
  · exact VM_0_14_2
  · exact VM_0_14_3
  · exact VM_0_14_4
  · exact VM_0_14_5

def EM_0_15_0 : PEnt := ([0, 2, 4, 1, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_15_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 15 default).2.2
    EM_0_15_0.1 true (samePerms.contains EM_0_15_0.1) EM_0_15_0.2.1 EM_0_15_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_15_1 : PEnt := ([2, 0, 4, 1, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_15_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 15 default).2.2
    EM_0_15_1.1 true (samePerms.contains EM_0_15_1.1) EM_0_15_1.2.1 EM_0_15_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_15_2 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 12 [0, 1] (some (2, 0, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_0_15_2 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 15 default).2.2
    EM_0_15_2.1 true (samePerms.contains EM_0_15_2.1) EM_0_15_2.2.1 EM_0_15_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_15_3 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_15_3 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 15 default).2.2
    EM_0_15_3.1 true (samePerms.contains EM_0_15_3.1) EM_0_15_3.2.1 EM_0_15_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_15_4 : PEnt := ([3, 2, 4, 1, 0], none,
  [.signedEnd 13 [0, 1] none ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 18], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_0_15_4 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 15 default).2.2
    EM_0_15_4.1 true (samePerms.contains EM_0_15_4.1) EM_0_15_4.2.1 EM_0_15_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_15_5 : PEnt := ([4, 2, 0, 1, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_15_5 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 15 default).2.2
    EM_0_15_5.1 true (samePerms.contains EM_0_15_5.1) EM_0_15_5.2.1 EM_0_15_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_15 : List PEnt := [EM_0_15_0, EM_0_15_1, EM_0_15_2, EM_0_15_3, EM_0_15_4, EM_0_15_5]

theorem CM_0_15_ok : covM (Nat.blt 15 survO.length) (survM.getD 0 default).1 (survB.getD 15 default).1 (survM.getD 0 default).2.2
      (survB.getD 15 default).2.2 CM_0_15 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 15 default).2.2 CM_0_15 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_15, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_0_15_0
  · exact VM_0_15_1
  · exact VM_0_15_2
  · exact VM_0_15_3
  · exact VM_0_15_4
  · exact VM_0_15_5

end P20.E138
