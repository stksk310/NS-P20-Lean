module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_12_10_0 : PEnt := ([1, 0, 2, 4, 3], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_10_0 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 10 default).2.2
    EM_12_10_0.1 true (samePerms.contains EM_12_10_0.1) EM_12_10_0.2.1 EM_12_10_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_10_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 3 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_10_1 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 10 default).2.2
    EM_12_10_1.1 true (samePerms.contains EM_12_10_1.1) EM_12_10_1.2.1 EM_12_10_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_10_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_10_2 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 10 default).2.2
    EM_12_10_2.1 true (samePerms.contains EM_12_10_2.1) EM_12_10_2.2.1 EM_12_10_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_12_10 : List PEnt := [EM_12_10_0, EM_12_10_1, EM_12_10_2]

theorem CM_12_10_ok : covM (Nat.blt 10 survO.length) (survM.getD 12 default).1 (survB.getD 10 default).1 (survM.getD 12 default).2.2
      (survB.getD 10 default).2.2 CM_12_10 = true ∧
    ValidM (survM.getD 12 default).2.2 (survB.getD 10 default).2.2 CM_12_10 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_12_10, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_12_10_0
  · exact VM_12_10_1
  · exact VM_12_10_2

def EM_12_11_0 : PEnt := ([0, 2, 3, 1, 4], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_11_0 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 11 default).2.2
    EM_12_11_0.1 true (samePerms.contains EM_12_11_0.1) EM_12_11_0.2.1 EM_12_11_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_11_1 : PEnt := ([0, 3, 2, 1, 4], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_11_1 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 11 default).2.2
    EM_12_11_1.1 true (samePerms.contains EM_12_11_1.1) EM_12_11_1.2.1 EM_12_11_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_11_2 : PEnt := ([0, 3, 2, 4, 1], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_11_2 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 11 default).2.2
    EM_12_11_2.1 true (samePerms.contains EM_12_11_2.1) EM_12_11_2.2.1 EM_12_11_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_11_3 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 3 [0, 1] (some (4, 2, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_11_3 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 11 default).2.2
    EM_12_11_3.1 true (samePerms.contains EM_12_11_3.1) EM_12_11_3.2.1 EM_12_11_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_11_4 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_11_4 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 11 default).2.2
    EM_12_11_4.1 true (samePerms.contains EM_12_11_4.1) EM_12_11_4.2.1 EM_12_11_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_11_5 : PEnt := ([3, 0, 2, 1, 4], none,
  [.signedAdd 14 [0, 1] (some (0, 4, 3)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 12 [0, 2] none 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 21 [0, 2] (some (0, 4, 2)) 3 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 14 [0, 3] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 12]]⟩⟩])
theorem VM_12_11_5 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 11 default).2.2
    EM_12_11_5.1 true (samePerms.contains EM_12_11_5.1) EM_12_11_5.2.1 EM_12_11_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_11_6 : PEnt := ([4, 2, 0, 3, 1], none,
  [.signedAdd 12 [0, 1] (some (3, 2, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 16 [0, 1] (some (0, 1, 3)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 20 [0, 1] (some (0, 2, 2)) 4 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 2] none 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 21 [0, 4] (some (3, 0, 2)) 0 8 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [2]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 2 [0, 5] (some (4, 1, 0)) 3 2 ⟨⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 65, [[]]⟩],
    .signedAdd 21 [0, 5] none 0 8 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 16 [0, 7] (some (0, 1, 3)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [6]]⟩⟩ [⟨(some 1), 4, 65, [[]]⟩],
    .signedAdd 20 [0, 7] (some (0, 2, 2)) 4 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨(some 1), 4, 65, [[]]⟩],
    .signedAdd 21 [0, 10] (some (3, 0, 2)) 0 8 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [5]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 63, [[]]⟩],
    .signedAdd 2 [0, 11] (some (4, 1, 0)) 3 2 ⟨⟨[0, 1], [[], [7]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 65, [[]]⟩],
    .signedAdd 21 [0, 11] none 0 8 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [8]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 64, [[]]⟩],
    .signedAdd 16 [0, 13] (some (2, 1, 0)) 2 8 ⟨⟨[0, 1], [[], [9]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [7]]⟩, ⟨(some 1), 6, 66, [[]]⟩],
    .signedAdd 12 [0, 14] (some (2, 1, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [11]]⟩⟩ [⟨(some 1), 7, 65, [[]]⟩],
    .signedAdd 2 [0, 18] (some (0, 1, 3)) 3 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [15]]⟩⟩ [⟨(some 1), 9, 65, [[]]⟩],
    .signedAdd 20 [0, 18] (some (0, 3, 0)) 4 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [12]]⟩, ⟨[], []⟩⟩ [⟨(some 1), 8, 65, [[]]⟩],
    .signedAdd 21 [0, 19] (some (2, 0, 0)) 0 8 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 7, 63, [[]]⟩],
    .signedAdd 21 [0, 19] (some (2, 1, 0)) 1 6 ⟨⟨[1, 0], [[], [12, 15]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[1], []]⟩, ⟨(some 0), 2, 64, [[]]⟩],
    .signedAdd 18 [1, 2] (some (1, 3, 2)) 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[1, 0], [[], [19]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[1], []]⟩, ⟨(some 0), 2, 65, [[]]⟩],
    .signedAdd 7 [1, 3] none 2 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[1], [4, 18, 21]]⟩⟩ [⟨(some 0), 2, 64, [[]]⟩],
    .signedAdd 15 [1, 3] (some (1, 2, 3)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[1], [4, 14]]⟩⟩ [⟨(some 0), 2, 63, [[]]⟩],
    .signedEnd 2 [1, 12] (some (0, 2, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [7]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[1, 0], [[], [15]]⟩, ⟨[0, 1], [[1], []]⟩⟩])
theorem VM_12_11_6 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 11 default).2.2
    EM_12_11_6.1 true (samePerms.contains EM_12_11_6.1) EM_12_11_6.2.1 EM_12_11_6.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_12_11 : List PEnt := [EM_12_11_0, EM_12_11_1, EM_12_11_2, EM_12_11_3, EM_12_11_4, EM_12_11_5, EM_12_11_6]

theorem CM_12_11_ok : covM (Nat.blt 11 survO.length) (survM.getD 12 default).1 (survB.getD 11 default).1 (survM.getD 12 default).2.2
      (survB.getD 11 default).2.2 CM_12_11 = true ∧
    ValidM (survM.getD 12 default).2.2 (survB.getD 11 default).2.2 CM_12_11 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_12_11, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_12_11_0
  · exact VM_12_11_1
  · exact VM_12_11_2
  · exact VM_12_11_3
  · exact VM_12_11_4
  · exact VM_12_11_5
  · exact VM_12_11_6

end P20.E138
