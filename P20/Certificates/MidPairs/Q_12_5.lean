module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_12_9_0 : PEnt := ([0, 2, 3, 1, 4], none,
  [.signedAdd 12 [0, 1] (some (2, 4, 3)) 2 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 16 [0, 1] (some (0, 2, 3)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 17 [0, 1] none 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 19 [0, 2] (some (0, 3, 2)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 17 [0, 3] (some (2, 4, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 14]]⟩⟩])
theorem VM_12_9_0 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 9 default).2.2
    EM_12_9_0.1 true (samePerms.contains EM_12_9_0.1) EM_12_9_0.2.1 EM_12_9_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_9_1 : PEnt := ([0, 3, 1, 2, 4], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_9_1 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 9 default).2.2
    EM_12_9_1.1 true (samePerms.contains EM_12_9_1.1) EM_12_9_1.2.1 EM_12_9_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_9_2 : PEnt := ([0, 3, 1, 4, 2], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_9_2 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 9 default).2.2
    EM_12_9_2.1 true (samePerms.contains EM_12_9_2.1) EM_12_9_2.2.1 EM_12_9_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_9_3 : PEnt := ([0, 3, 2, 1, 4], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_9_3 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 9 default).2.2
    EM_12_9_3.1 true (samePerms.contains EM_12_9_3.1) EM_12_9_3.2.1 EM_12_9_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_9_4 : PEnt := ([2, 0, 3, 1, 4], none,
  [.signedAdd 12 [0, 1] none 2 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 17 [0, 1] (some (3, 4, 2)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 19 [0, 1] (some (0, 4, 2)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 17 [0, 2] none 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 19 [0, 3] (some (0, 4, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 14]]⟩⟩])
theorem VM_12_9_4 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 9 default).2.2
    EM_12_9_4.1 true (samePerms.contains EM_12_9_4.1) EM_12_9_4.2.1 EM_12_9_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_9_5 : PEnt := ([2, 0, 3, 4, 1], none,
  [.signedAdd 15 [0, 1] (some (0, 1, 3)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 20 [0, 3] (some (0, 1, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 18]]⟩⟩])
theorem VM_12_9_5 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 9 default).2.2
    EM_12_9_5.1 true (samePerms.contains EM_12_9_5.1) EM_12_9_5.2.1 EM_12_9_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_9_6 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 3 [0, 1] (some (4, 2, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_9_6 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 9 default).2.2
    EM_12_9_6.1 true (samePerms.contains EM_12_9_6.1) EM_12_9_6.2.1 EM_12_9_6.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_9_7 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 3 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_9_7 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 9 default).2.2
    EM_12_9_7.1 true (samePerms.contains EM_12_9_7.1) EM_12_9_7.2.1 EM_12_9_7.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_9_8 : PEnt := ([2, 3, 0, 1, 4], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_9_8 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 9 default).2.2
    EM_12_9_8.1 true (samePerms.contains EM_12_9_8.1) EM_12_9_8.2.1 EM_12_9_8.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_9_9 : PEnt := ([2, 3, 0, 4, 1], none,
  [.signedAdd 20 [0, 1] (some (0, 4, 2)) 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 14 [0, 2] (some (0, 2, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 15]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_12_9_9 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 9 default).2.2
    EM_12_9_9.1 true (samePerms.contains EM_12_9_9.1) EM_12_9_9.2.1 EM_12_9_9.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_9_10 : PEnt := ([2, 3, 4, 0, 1], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_9_10 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 9 default).2.2
    EM_12_9_10.1 true (samePerms.contains EM_12_9_10.1) EM_12_9_10.2.1 EM_12_9_10.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_9_11 : PEnt := ([2, 3, 4, 1, 0], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_9_11 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 9 default).2.2
    EM_12_9_11.1 true (samePerms.contains EM_12_9_11.1) EM_12_9_11.2.1 EM_12_9_11.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_9_12 : PEnt := ([3, 0, 1, 4, 2], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_9_12 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 9 default).2.2
    EM_12_9_12.1 true (samePerms.contains EM_12_9_12.1) EM_12_9_12.2.1 EM_12_9_12.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_9_13 : PEnt := ([3, 2, 0, 1, 4], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_9_13 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 9 default).2.2
    EM_12_9_13.1 true (samePerms.contains EM_12_9_13.1) EM_12_9_13.2.1 EM_12_9_13.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_9_14 : PEnt := ([3, 2, 0, 4, 1], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_9_14 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 9 default).2.2
    EM_12_9_14.1 true (samePerms.contains EM_12_9_14.1) EM_12_9_14.2.1 EM_12_9_14.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_9_15 : PEnt := ([3, 2, 4, 0, 1], none,
  [.signedAdd 12 [0, 1] none 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 15 [0, 1] (some (0, 1, 3)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 22 [0, 1] (some (0, 2, 2)) 2 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 16 [0, 2] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 15]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_12_9_15 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 9 default).2.2
    EM_12_9_15.1 true (samePerms.contains EM_12_9_15.1) EM_12_9_15.2.1 EM_12_9_15.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_9_16 : PEnt := ([3, 2, 4, 1, 0], none,
  [.signedAdd 12 [0, 1] none 2 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 20 [0, 1] (some (0, 4, 2)) 4 10 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 14 [0, 2] (some (0, 1, 3)) 1 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 12]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 0), 2, 63, [[]]⟩],
    .signedEnd 16 [0, 2] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 15]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_12_9_16 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 9 default).2.2
    EM_12_9_16.1 true (samePerms.contains EM_12_9_16.1) EM_12_9_16.2.1 EM_12_9_16.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_12_9 : List PEnt := [EM_12_9_0, EM_12_9_1, EM_12_9_2, EM_12_9_3, EM_12_9_4, EM_12_9_5, EM_12_9_6, EM_12_9_7, EM_12_9_8, EM_12_9_9, EM_12_9_10, EM_12_9_11, EM_12_9_12, EM_12_9_13, EM_12_9_14, EM_12_9_15, EM_12_9_16]

theorem CM_12_9_ok : covM (Nat.blt 9 survO.length) (survM.getD 12 default).1 (survB.getD 9 default).1 (survM.getD 12 default).2.2
      (survB.getD 9 default).2.2 CM_12_9 = true ∧
    ValidM (survM.getD 12 default).2.2 (survB.getD 9 default).2.2 CM_12_9 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_12_9, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_12_9_0
  · exact VM_12_9_1
  · exact VM_12_9_2
  · exact VM_12_9_3
  · exact VM_12_9_4
  · exact VM_12_9_5
  · exact VM_12_9_6
  · exact VM_12_9_7
  · exact VM_12_9_8
  · exact VM_12_9_9
  · exact VM_12_9_10
  · exact VM_12_9_11
  · exact VM_12_9_12
  · exact VM_12_9_13
  · exact VM_12_9_14
  · exact VM_12_9_15
  · exact VM_12_9_16

end P20.E138
