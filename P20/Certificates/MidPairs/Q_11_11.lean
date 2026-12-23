module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_11_23_0 : PEnt := ([0, 2, 3, 1, 4], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_23_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 23 default).2.2
    EM_11_23_0.1 true (samePerms.contains EM_11_23_0.1) EM_11_23_0.2.1 EM_11_23_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_23_1 : PEnt := ([0, 3, 2, 1, 4], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_23_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 23 default).2.2
    EM_11_23_1.1 true (samePerms.contains EM_11_23_1.1) EM_11_23_1.2.1 EM_11_23_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_23_2 : PEnt := ([0, 3, 2, 4, 1], none,
  [.signedEnd 18 [0, 1] none ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[1, 0], [[], [2, 14]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_23_2 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 23 default).2.2
    EM_11_23_2.1 true (samePerms.contains EM_11_23_2.1) EM_11_23_2.2.1 EM_11_23_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_23_3 : PEnt := ([2, 0, 3, 4, 1], none,
  [.signedAdd 12 [0, 1] none 2 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 13 [0, 2] none 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 13 [0, 2] (some (4, 3, 3)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 16 [0, 2] (some (0, 4, 3)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 20 [0, 2] (some (0, 3, 2)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 13 [0, 3] (some (2, 4, 3)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 1 [0, 4] (some (3, 1, 0)) 2 2 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 65, [[]]⟩],
    .signedAdd 22 [0, 4] (some (3, 2, 2)) 2 9 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 18 [0, 5] (some (4, 1, 2)) 3 7 ⟨⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 65, [[]]⟩],
    .signedAdd 20 [0, 5] (some (4, 1, 2)) 3 8 ⟨⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [3]]⟩, ⟨(some 1), 3, 65, [[]]⟩],
    .signedAdd 22 [0, 5] (some (2, 1, 2)) 2 9 ⟨⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 13 [0, 8] (some (4, 3, 3)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [5]]⟩, ⟨[], []⟩⟩ [⟨(some 1), 4, 66, [[]]⟩],
    .signedAdd 16 [0, 8] (some (0, 4, 3)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [5]]⟩, ⟨[], []⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 20 [0, 8] (some (0, 3, 2)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [6]]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 1 [0, 10] (some (3, 1, 0)) 2 2 ⟨⟨[0, 1], [[], [5]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 65, [[]]⟩],
    .signedAdd 22 [0, 10] (some (3, 2, 2)) 2 9 ⟨⟨[0, 1], [[], [5]]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 64, [[]]⟩],
    .signedAdd 18 [0, 11] (some (4, 1, 2)) 3 7 ⟨⟨[0, 1], [[], [7]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 65, [[]]⟩],
    .signedAdd 20 [0, 11] (some (4, 1, 2)) 3 8 ⟨⟨[0, 1], [[], [7]]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 65, [[]]⟩],
    .signedAdd 1 [0, 17] (some (4, 1, 2)) 2 2 ⟨⟨[0, 1], [[], [14]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 7, 65, [[]]⟩],
    .signedAdd 1 [0, 19] (some (0, 1, 3)) 2 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [15]]⟩⟩ [⟨(some 1), 8, 65, [[]]⟩],
    .signedAdd 3 [0, 19] (some (0, 1, 3)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [11]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨(some 1), 8, 65, [[]]⟩],
    .signedAdd 22 [0, 19] (some (0, 2, 0)) 2 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [15]]⟩⟩ [⟨(some 1), 8, 64, [[]]⟩],
    .signedAdd 22 [0, 19] (some (0, 4, 0)) 2 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [15]]⟩⟩ [⟨(some 1), 8, 65, [[]]⟩],
    .signedAdd 19 [1, 2] (some (1, 2, 2)) 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[21], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 2 [1, 3] (some (3, 4, 0)) 3 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [4, 12, 22]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 8 [1, 3] (some (3, 4, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [4, 12, 25]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 19 [1, 3] none ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[21], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [27]]⟩⟩])
theorem VM_11_23_3 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 23 default).2.2
    EM_11_23_3.1 true (samePerms.contains EM_11_23_3.1) EM_11_23_3.2.1 EM_11_23_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_23_4 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_23_4 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 23 default).2.2
    EM_11_23_4.1 true (samePerms.contains EM_11_23_4.1) EM_11_23_4.2.1 EM_11_23_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_23_5 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_23_5 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 23 default).2.2
    EM_11_23_5.1 true (samePerms.contains EM_11_23_5.1) EM_11_23_5.2.1 EM_11_23_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_23_6 : PEnt := ([2, 3, 0, 4, 1], none,
  [.signedAdd 15 [0, 1] (some (0, 2, 3)) 2 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 22 [0, 1] (some (0, 2, 2)) 2 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 12 [0, 2] none 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 2] (some (4, 3, 3)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 14 [0, 2] (some (0, 1, 3)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 12 [0, 3] (some (2, 4, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 12]]⟩⟩])
theorem VM_11_23_6 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 23 default).2.2
    EM_11_23_6.1 true (samePerms.contains EM_11_23_6.1) EM_11_23_6.2.1 EM_11_23_6.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_23_7 : PEnt := ([3, 0, 2, 1, 4], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_23_7 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 23 default).2.2
    EM_11_23_7.1 true (samePerms.contains EM_11_23_7.1) EM_11_23_7.2.1 EM_11_23_7.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_23_8 : PEnt := ([3, 2, 0, 1, 4], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_23_8 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 23 default).2.2
    EM_11_23_8.1 true (samePerms.contains EM_11_23_8.1) EM_11_23_8.2.1 EM_11_23_8.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_23_9 : PEnt := ([3, 2, 0, 4, 1], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_23_9 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 23 default).2.2
    EM_11_23_9.1 true (samePerms.contains EM_11_23_9.1) EM_11_23_9.2.1 EM_11_23_9.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_23_10 : PEnt := ([4, 2, 0, 3, 1], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_23_10 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 23 default).2.2
    EM_11_23_10.1 true (samePerms.contains EM_11_23_10.1) EM_11_23_10.2.1 EM_11_23_10.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_23 : List PEnt := [EM_11_23_0, EM_11_23_1, EM_11_23_2, EM_11_23_3, EM_11_23_4, EM_11_23_5, EM_11_23_6, EM_11_23_7, EM_11_23_8, EM_11_23_9, EM_11_23_10]

theorem CM_11_23_ok : covM (Nat.blt 23 survO.length) (survM.getD 11 default).1 (survB.getD 23 default).1 (survM.getD 11 default).2.2
      (survB.getD 23 default).2.2 CM_11_23 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 23 default).2.2 CM_11_23 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_23, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_11_23_0
  · exact VM_11_23_1
  · exact VM_11_23_2
  · exact VM_11_23_3
  · exact VM_11_23_4
  · exact VM_11_23_5
  · exact VM_11_23_6
  · exact VM_11_23_7
  · exact VM_11_23_8
  · exact VM_11_23_9
  · exact VM_11_23_10

end P20.E138
