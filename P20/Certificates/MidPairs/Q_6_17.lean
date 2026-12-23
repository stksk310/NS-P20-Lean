module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_6_32_0 : PEnt := ([1, 0, 2, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 17 [0, 1] (some (2, 1, 2)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 21 [0, 1] (some (0, 2, 2)) 3 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 4 [0, 3] (some (3, 1, 0)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 10 [0, 3] (some (3, 1, 0)) 0 5 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 15 [0, 3] none 0 7 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 20 [0, 3] (some (4, 1, 2)) 4 7 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 10 [0, 4] none 0 5 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 10], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 15 [0, 4] (some (4, 0, 3)) 0 7 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 12], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 63, [[]]⟩],
    .signedAdd 21 [0, 5] (some (0, 1, 2)) 3 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [2]]⟩, ⟨(some 1), 3, 65, [[]]⟩],
    .signedAdd 5 [0, 7] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [5]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 65, [[]]⟩],
    .signedAdd 17 [0, 7] (some (2, 1, 2)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [5]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 66, [[]]⟩],
    .signedAdd 4 [0, 9] (some (3, 1, 0)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [7]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 15 [0, 9] none 0 7 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [7]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 4 [0, 10] none 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], [9]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 64, [[]]⟩],
    .signedAdd 3 [0, 13] (some (2, 1, 2)) 2 3 ⟨⟨[1, 0], [[], [10, 2]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 4 [0, 13] none 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [9]]⟩, ⟨(some 1), 6, 64, [[]]⟩],
    .signedAdd 4 [0, 13] (some (0, 1, 2)) 1 3 ⟨⟨[1, 0], [[], [10, 4]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 0), 2, 63, [[]]⟩],
    .signedAdd 9 [0, 13] (some (2, 1, 2)) 2 5 ⟨⟨[1, 0], [[], [10, 6]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 10 [0, 13] (some (0, 1, 2)) 1 5 ⟨⟨[1, 0], [[], [10, 8]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 0), 2, 63, [[]]⟩],
    .signedAdd 15 [0, 13] none 1 6 ⟨⟨[1, 0], [[], [10, 13]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[1], []]⟩, ⟨(some 0), 2, 64, [[]]⟩],
    .signedAdd 16 [0, 13] (some (2, 1, 0)) 2 6 ⟨⟨[1, 0], [[], [10, 15]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 2 [0, 18] none 4 2 ⟨⟨[0, 1], [[], [16]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [14]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨(some 1), 6, 65, [[]]⟩],
    .signedAdd 2 [0, 18] (some (4, 2, 3)) 4 2 ⟨⟨[0, 1], [[], [16]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [14]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨(some 1), 6, 66, [[]]⟩],
    .signedAdd 17 [0, 18] (some (2, 0, 0)) 2 7 ⟨⟨[0, 1], [[], [16]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [11]]⟩⟩ [⟨(some 1), 8, 66, [[]]⟩],
    .signedAdd 20 [0, 18] none 4 7 ⟨⟨[0, 1], [[], [16]]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [14]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨(some 1), 6, 65, [[]]⟩],
    .signedAdd 20 [0, 18] (some (4, 2, 0)) 4 7 ⟨⟨[0, 1], [[], [16]]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [14]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [11]]⟩, ⟨(some 1), 6, 66, [[]]⟩],
    .signedAdd 5 [0, 19] (some (2, 1, 3)) 3 3 ⟨⟨[0, 1], [[], [18]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 8, 65, [[]]⟩],
    .signedEnd 5 [0, 21] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], [15]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [17]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_6_32_0 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 32 default).2.2
    EM_6_32_0.1 true (samePerms.contains EM_6_32_0.1) EM_6_32_0.2.1 EM_6_32_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_32_1 : PEnt := ([2, 0, 3, 4, 1], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_32_1 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 32 default).2.2
    EM_6_32_1.1 true (samePerms.contains EM_6_32_1.1) EM_6_32_1.2.1 EM_6_32_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_32_2 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 4, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_6_32_2 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 32 default).2.2
    EM_6_32_2.1 true (samePerms.contains EM_6_32_2.1) EM_6_32_2.2.1 EM_6_32_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_32_3 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 4, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_6_32_3 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 32 default).2.2
    EM_6_32_3.1 true (samePerms.contains EM_6_32_3.1) EM_6_32_3.2.1 EM_6_32_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_32_4 : PEnt := ([2, 3, 0, 1, 4], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_32_4 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 32 default).2.2
    EM_6_32_4.1 true (samePerms.contains EM_6_32_4.1) EM_6_32_4.2.1 EM_6_32_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_32_5 : PEnt := ([2, 3, 0, 4, 1], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_32_5 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 32 default).2.2
    EM_6_32_5.1 true (samePerms.contains EM_6_32_5.1) EM_6_32_5.2.1 EM_6_32_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_32_6 : PEnt := ([3, 2, 0, 4, 1], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 1] (some (4, 2, 3)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 15 [0, 1] (some (0, 1, 3)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 21 [0, 1] (some (0, 2, 2)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 18], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 12 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_6_32_6 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 32 default).2.2
    EM_6_32_6.1 true (samePerms.contains EM_6_32_6.1) EM_6_32_6.2.1 EM_6_32_6.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_6_32 : List PEnt := [EM_6_32_0, EM_6_32_1, EM_6_32_2, EM_6_32_3, EM_6_32_4, EM_6_32_5, EM_6_32_6]

theorem CM_6_32_ok : covM (Nat.blt 32 survO.length) (survM.getD 6 default).1 (survB.getD 32 default).1 (survM.getD 6 default).2.2
      (survB.getD 32 default).2.2 CM_6_32 = true ∧
    ValidM (survM.getD 6 default).2.2 (survB.getD 32 default).2.2 CM_6_32 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_6_32, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_6_32_0
  · exact VM_6_32_1
  · exact VM_6_32_2
  · exact VM_6_32_3
  · exact VM_6_32_4
  · exact VM_6_32_5
  · exact VM_6_32_6

def EM_6_33_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 4 [0, 1] (some (0, 4, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_6_33_0 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 33 default).2.2
    EM_6_33_0.1 true (samePerms.contains EM_6_33_0.1) EM_6_33_0.2.1 EM_6_33_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_33_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 4 [0, 1] (some (0, 3, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_6_33_1 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 33 default).2.2
    EM_6_33_1.1 true (samePerms.contains EM_6_33_1.1) EM_6_33_1.2.1 EM_6_33_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_6_33 : List PEnt := [EM_6_33_0, EM_6_33_1]

theorem CM_6_33_ok : covM (Nat.blt 33 survO.length) (survM.getD 6 default).1 (survB.getD 33 default).1 (survM.getD 6 default).2.2
      (survB.getD 33 default).2.2 CM_6_33 = true ∧
    ValidM (survM.getD 6 default).2.2 (survB.getD 33 default).2.2 CM_6_33 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_6_33, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_6_33_0
  · exact VM_6_33_1

def EM_6_34_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_6_34_0 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 34 default).2.2
    EM_6_34_0.1 true (samePerms.contains EM_6_34_0.1) EM_6_34_0.2.1 EM_6_34_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_34_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_6_34_1 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 34 default).2.2
    EM_6_34_1.1 true (samePerms.contains EM_6_34_1.1) EM_6_34_1.2.1 EM_6_34_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_6_34 : List PEnt := [EM_6_34_0, EM_6_34_1]

theorem CM_6_34_ok : covM (Nat.blt 34 survO.length) (survM.getD 6 default).1 (survB.getD 34 default).1 (survM.getD 6 default).2.2
      (survB.getD 34 default).2.2 CM_6_34 = true ∧
    ValidM (survM.getD 6 default).2.2 (survB.getD 34 default).2.2 CM_6_34 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_6_34, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_6_34_0
  · exact VM_6_34_1

end P20.E138
