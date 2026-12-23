module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_6_10_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 4 [0, 1] (some (0, 3, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_6_10_0 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 10 default).2.2
    EM_6_10_0.1 true (samePerms.contains EM_6_10_0.1) EM_6_10_0.2.1 EM_6_10_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_10_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_10_1 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 10 default).2.2
    EM_6_10_1.1 true (samePerms.contains EM_6_10_1.1) EM_6_10_1.2.1 EM_6_10_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_10_2 : PEnt := ([4, 2, 0, 1, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_10_2 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 10 default).2.2
    EM_6_10_2.1 true (samePerms.contains EM_6_10_2.1) EM_6_10_2.2.1 EM_6_10_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_6_10 : List PEnt := [EM_6_10_0, EM_6_10_1, EM_6_10_2]

theorem CM_6_10_ok : covM (Nat.blt 10 survO.length) (survM.getD 6 default).1 (survB.getD 10 default).1 (survM.getD 6 default).2.2
      (survB.getD 10 default).2.2 CM_6_10 = true ∧
    ValidM (survM.getD 6 default).2.2 (survB.getD 10 default).2.2 CM_6_10 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_6_10, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_6_10_0
  · exact VM_6_10_1
  · exact VM_6_10_2

def EM_6_11_0 : PEnt := ([1, 0, 2, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 1] none 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 1] (some (3, 2, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 17 [0, 1] (some (2, 1, 2)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 21 [0, 1] (some (0, 2, 2)) 3 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 18], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 4 [0, 3] (some (3, 1, 0)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 10 [0, 3] (some (3, 1, 0)) 0 5 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 15 [0, 3] none 0 7 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 20 [0, 3] (some (4, 1, 2)) 4 6 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 10 [0, 4] none 0 5 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 10], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 13 [0, 4] (some (4, 0, 3)) 0 6 ⟨⟨[], []⟩, ⟨[0, 1], [[1], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 63, [[]]⟩],
    .signedAdd 15 [0, 4] (some (4, 0, 3)) 0 7 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 14], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 63, [[]]⟩],
    .signedAdd 5 [0, 7] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [5]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 65, [[]]⟩],
    .signedAdd 12 [0, 7] none 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [5]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 65, [[]]⟩],
    .signedAdd 12 [0, 7] (some (3, 2, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [5]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 66, [[]]⟩],
    .signedAdd 17 [0, 7] (some (2, 1, 2)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [5]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 66, [[]]⟩],
    .signedAdd 21 [0, 7] (some (0, 2, 2)) 3 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 18], []]⟩, ⟨[0, 1], [[], [5]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 65, [[]]⟩],
    .signedAdd 4 [0, 9] (some (3, 1, 0)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [7]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 15 [0, 9] none 0 7 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [7]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 4 [0, 10] none 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], [9]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 64, [[]]⟩],
    .signedAdd 3 [0, 13] (some (2, 1, 2)) 2 3 ⟨⟨[1, 0], [[], [8, 2]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 4 [0, 13] none 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [7]]⟩, ⟨(some 1), 6, 64, [[]]⟩],
    .signedEnd 4 [0, 13] (some (0, 4, 2)) ⟨⟨[1, 0], [[], [8, 11, 21]]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_6_11_0 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 11 default).2.2
    EM_6_11_0.1 true (samePerms.contains EM_6_11_0.1) EM_6_11_0.2.1 EM_6_11_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_11_1 : PEnt := ([2, 0, 3, 4, 1], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_11_1 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 11 default).2.2
    EM_6_11_1.1 true (samePerms.contains EM_6_11_1.1) EM_6_11_1.2.1 EM_6_11_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_11_2 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 4, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_6_11_2 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 11 default).2.2
    EM_6_11_2.1 true (samePerms.contains EM_6_11_2.1) EM_6_11_2.2.1 EM_6_11_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_11_3 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 4, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_6_11_3 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 11 default).2.2
    EM_6_11_3.1 true (samePerms.contains EM_6_11_3.1) EM_6_11_3.2.1 EM_6_11_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_11_4 : PEnt := ([2, 3, 0, 1, 4], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_11_4 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 11 default).2.2
    EM_6_11_4.1 true (samePerms.contains EM_6_11_4.1) EM_6_11_4.2.1 EM_6_11_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_11_5 : PEnt := ([2, 3, 0, 4, 1], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_11_5 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 11 default).2.2
    EM_6_11_5.1 true (samePerms.contains EM_6_11_5.1) EM_6_11_5.2.1 EM_6_11_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_11_6 : PEnt := ([3, 2, 0, 4, 1], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 1] (some (4, 2, 3)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 15 [0, 1] (some (0, 1, 3)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 21 [0, 1] (some (0, 2, 2)) 3 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 12 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_6_11_6 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 11 default).2.2
    EM_6_11_6.1 true (samePerms.contains EM_6_11_6.1) EM_6_11_6.2.1 EM_6_11_6.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_6_11 : List PEnt := [EM_6_11_0, EM_6_11_1, EM_6_11_2, EM_6_11_3, EM_6_11_4, EM_6_11_5, EM_6_11_6]

theorem CM_6_11_ok : covM (Nat.blt 11 survO.length) (survM.getD 6 default).1 (survB.getD 11 default).1 (survM.getD 6 default).2.2
      (survB.getD 11 default).2.2 CM_6_11 = true ∧
    ValidM (survM.getD 6 default).2.2 (survB.getD 11 default).2.2 CM_6_11 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_6_11, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_6_11_0
  · exact VM_6_11_1
  · exact VM_6_11_2
  · exact VM_6_11_3
  · exact VM_6_11_4
  · exact VM_6_11_5
  · exact VM_6_11_6

end P20.E138
