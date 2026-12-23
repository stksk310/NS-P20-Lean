module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_12_23_0 : PEnt := ([0, 2, 3, 1, 4], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_23_0 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 23 default).2.2
    EM_12_23_0.1 true (samePerms.contains EM_12_23_0.1) EM_12_23_0.2.1 EM_12_23_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_23_1 : PEnt := ([0, 3, 2, 1, 4], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_23_1 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 23 default).2.2
    EM_12_23_1.1 true (samePerms.contains EM_12_23_1.1) EM_12_23_1.2.1 EM_12_23_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_23_2 : PEnt := ([0, 3, 2, 4, 1], none,
  [.cycle 3 1 [4, 2]])
theorem VM_12_23_2 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 23 default).2.2
    EM_12_23_2.1 true (samePerms.contains EM_12_23_2.1) EM_12_23_2.2.1 EM_12_23_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_23_3 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 3 [0, 1] (some (4, 2, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_23_3 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 23 default).2.2
    EM_12_23_3.1 true (samePerms.contains EM_12_23_3.1) EM_12_23_3.2.1 EM_12_23_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_23_4 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_12_23_4 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 23 default).2.2
    EM_12_23_4.1 true (samePerms.contains EM_12_23_4.1) EM_12_23_4.2.1 EM_12_23_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_23_5 : PEnt := ([3, 0, 2, 1, 4], none,
  [.signedAdd 13 [0, 1] none 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 13 [0, 1] (some (4, 2, 3)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 15 [0, 1] (some (0, 4, 3)) 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 13 [0, 3] (some (2, 4, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 14]]⟩⟩])
theorem VM_12_23_5 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 23 default).2.2
    EM_12_23_5.1 true (samePerms.contains EM_12_23_5.1) EM_12_23_5.2.1 EM_12_23_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_23_6 : PEnt := ([4, 2, 0, 3, 1], none,
  [.signedAdd 12 [0, 1] (some (3, 2, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 14 [0, 1] (some (0, 4, 3)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 17 [0, 1] (some (0, 1, 3)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 21 [0, 1] (some (0, 2, 2)) 4 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 2] none 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 14 [0, 3] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 12]]⟩⟩])
theorem VM_12_23_6 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 23 default).2.2
    EM_12_23_6.1 true (samePerms.contains EM_12_23_6.1) EM_12_23_6.2.1 EM_12_23_6.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_12_23 : List PEnt := [EM_12_23_0, EM_12_23_1, EM_12_23_2, EM_12_23_3, EM_12_23_4, EM_12_23_5, EM_12_23_6]

theorem CM_12_23_ok : covM (Nat.blt 23 survO.length) (survM.getD 12 default).1 (survB.getD 23 default).1 (survM.getD 12 default).2.2
      (survB.getD 23 default).2.2 CM_12_23 = true ∧
    ValidM (survM.getD 12 default).2.2 (survB.getD 23 default).2.2 CM_12_23 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_12_23, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_12_23_0
  · exact VM_12_23_1
  · exact VM_12_23_2
  · exact VM_12_23_3
  · exact VM_12_23_4
  · exact VM_12_23_5
  · exact VM_12_23_6

def EM_12_24_0 : PEnt := ([0, 2, 3, 1, 4], none,
  [.cycle 1 1 [12, 10]])
theorem VM_12_24_0 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 24 default).2.2
    EM_12_24_0.1 true (samePerms.contains EM_12_24_0.1) EM_12_24_0.2.1 EM_12_24_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_24_1 : PEnt := ([0, 3, 2, 1, 4], none,
  [.cycle 1 1 [10, 8]])
theorem VM_12_24_1 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 24 default).2.2
    EM_12_24_1.1 true (samePerms.contains EM_12_24_1.1) EM_12_24_1.2.1 EM_12_24_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_24_2 : PEnt := ([2, 0, 3, 4, 1], none,
  [.cycle 1 1 [10, 8]])
theorem VM_12_24_2 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 24 default).2.2
    EM_12_24_2.1 true (samePerms.contains EM_12_24_2.1) EM_12_24_2.2.1 EM_12_24_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_24_3 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [14, 12]])
theorem VM_12_24_3 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 24 default).2.2
    EM_12_24_3.1 true (samePerms.contains EM_12_24_3.1) EM_12_24_3.2.1 EM_12_24_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_12_24_4 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [14, 12]])
theorem VM_12_24_4 : checkPairCase (survM.getD 12 default).2.2 (survB.getD 24 default).2.2
    EM_12_24_4.1 true (samePerms.contains EM_12_24_4.1) EM_12_24_4.2.1 EM_12_24_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_12_24 : List PEnt := [EM_12_24_0, EM_12_24_1, EM_12_24_2, EM_12_24_3, EM_12_24_4]

theorem CM_12_24_ok : covM (Nat.blt 24 survO.length) (survM.getD 12 default).1 (survB.getD 24 default).1 (survM.getD 12 default).2.2
      (survB.getD 24 default).2.2 CM_12_24 = true ∧
    ValidM (survM.getD 12 default).2.2 (survB.getD 24 default).2.2 CM_12_24 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_12_24, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact VM_12_24_0
  · exact VM_12_24_1
  · exact VM_12_24_2
  · exact VM_12_24_3
  · exact VM_12_24_4

end P20.E138
