module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_12_7_0 : PEnt := ([1, 2, 3, 4, 0], none,
  [.signedAdd 12 [0, 1] none 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 1] (some (4, 2, 3)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 17 [0, 1] none 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 21 [0, 2] (some (0, 3, 2)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 12 [0, 3] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 12]]⟩⟩])
theorem VM_12_7_0 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 7 default).2.2
    EM_12_7_0.1 true (samePerms.contains EM_12_7_0.1) EM_12_7_0.2.1 EM_12_7_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_7_1 : PEnt := ([1, 3, 2, 4, 0], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_7_1 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 7 default).2.2
    EM_12_7_1.1 true (samePerms.contains EM_12_7_1.1) EM_12_7_1.2.1 EM_12_7_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_7_2 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 3 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 4, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_7_2 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 7 default).2.2
    EM_12_7_2.1 true (samePerms.contains EM_12_7_2.1) EM_12_7_2.2.1 EM_12_7_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_7_3 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 3 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 12 [0, 1] (some (3, 4, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 20 [0, 1] (some (0, 2, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 13], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 20 [0, 1] (some (0, 4, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 13], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 12 [0, 2] (some (2, 0, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 12]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_12_7_3 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 7 default).2.2
    EM_12_7_3.1 true (samePerms.contains EM_12_7_3.1) EM_12_7_3.2.1 EM_12_7_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_12_7 : List PEnt := [EM_12_7_0, EM_12_7_1, EM_12_7_2, EM_12_7_3]

theorem CM_12_7_ok : covM (Nat.blt 7 survO.length) (survM.getD 12 default).1 (survB.getD 7 default).1 (survM.getD 12 default).2.2
      (survB.getD 7 default).2.2 CM_12_7 = true ∧
    ValidM (survM.getD 12 default).2.2 (survB.getD 7 default).2.2 CM_12_7 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_12_7, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact VM_12_7_0
  · exact VM_12_7_1
  · exact VM_12_7_2
  · exact VM_12_7_3

def EM_12_8_0 : PEnt := ([2, 0, 3, 1, 4], none,
  [.signedAdd 12 [0, 1] none 2 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 17 [0, 1] (some (3, 4, 2)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 19 [0, 1] (some (0, 4, 2)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 17 [0, 2] none 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 19 [0, 3] (some (0, 4, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 14]]⟩⟩])
theorem VM_12_8_0 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 8 default).2.2
    EM_12_8_0.1 true (samePerms.contains EM_12_8_0.1) EM_12_8_0.2.1 EM_12_8_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_8_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 3 [0, 1] (some (4, 2, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_8_1 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 8 default).2.2
    EM_12_8_1.1 true (samePerms.contains EM_12_8_1.1) EM_12_8_1.2.1 EM_12_8_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_8_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 3 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_8_2 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 8 default).2.2
    EM_12_8_2.1 true (samePerms.contains EM_12_8_2.1) EM_12_8_2.2.1 EM_12_8_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_8_3 : PEnt := ([2, 3, 0, 1, 4], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_8_3 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 8 default).2.2
    EM_12_8_3.1 true (samePerms.contains EM_12_8_3.1) EM_12_8_3.2.1 EM_12_8_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_8_4 : PEnt := ([3, 2, 0, 1, 4], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_8_4 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 8 default).2.2
    EM_12_8_4.1 true (samePerms.contains EM_12_8_4.1) EM_12_8_4.2.1 EM_12_8_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_8_5 : PEnt := ([3, 2, 0, 4, 1], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_8_5 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 8 default).2.2
    EM_12_8_5.1 true (samePerms.contains EM_12_8_5.1) EM_12_8_5.2.1 EM_12_8_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_8_6 : PEnt := ([3, 2, 4, 0, 1], none,
  [.signedAdd 12 [0, 1] none 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 15 [0, 1] (some (0, 1, 3)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 22 [0, 1] (some (0, 2, 2)) 2 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 16 [0, 2] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 15]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_12_8_6 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 8 default).2.2
    EM_12_8_6.1 true (samePerms.contains EM_12_8_6.1) EM_12_8_6.2.1 EM_12_8_6.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_12_8 : List PEnt := [EM_12_8_0, EM_12_8_1, EM_12_8_2, EM_12_8_3, EM_12_8_4, EM_12_8_5, EM_12_8_6]

theorem CM_12_8_ok : covM (Nat.blt 8 survO.length) (survM.getD 12 default).1 (survB.getD 8 default).1 (survM.getD 12 default).2.2
      (survB.getD 8 default).2.2 CM_12_8 = true ∧
    ValidM (survM.getD 12 default).2.2 (survB.getD 8 default).2.2 CM_12_8 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_12_8, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_12_8_0
  · exact VM_12_8_1
  · exact VM_12_8_2
  · exact VM_12_8_3
  · exact VM_12_8_4
  · exact VM_12_8_5
  · exact VM_12_8_6

end P20.E138
