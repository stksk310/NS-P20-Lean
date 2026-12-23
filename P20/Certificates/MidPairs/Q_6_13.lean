module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_6_23_0 : PEnt := ([1, 0, 2, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 1] (some (4, 2, 3)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 18 [0, 1] (some (2, 1, 2)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 22 [0, 1] (some (0, 2, 2)) 3 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 18], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 12 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_6_23_0 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 23 default).2.2
    EM_6_23_0.1 true (samePerms.contains EM_6_23_0.1) EM_6_23_0.2.1 EM_6_23_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_23_1 : PEnt := ([2, 0, 3, 4, 1], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_23_1 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 23 default).2.2
    EM_6_23_1.1 true (samePerms.contains EM_6_23_1.1) EM_6_23_1.2.1 EM_6_23_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_23_2 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 4, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_6_23_2 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 23 default).2.2
    EM_6_23_2.1 true (samePerms.contains EM_6_23_2.1) EM_6_23_2.2.1 EM_6_23_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_23_3 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 4, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_6_23_3 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 23 default).2.2
    EM_6_23_3.1 true (samePerms.contains EM_6_23_3.1) EM_6_23_3.2.1 EM_6_23_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_23_4 : PEnt := ([2, 3, 0, 1, 4], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_23_4 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 23 default).2.2
    EM_6_23_4.1 true (samePerms.contains EM_6_23_4.1) EM_6_23_4.2.1 EM_6_23_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_23_5 : PEnt := ([2, 3, 0, 4, 1], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_23_5 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 23 default).2.2
    EM_6_23_5.1 true (samePerms.contains EM_6_23_5.1) EM_6_23_5.2.1 EM_6_23_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_23_6 : PEnt := ([3, 2, 0, 4, 1], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 1] (some (4, 2, 3)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 14 [0, 1] (some (0, 3, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 16 [0, 1] (some (0, 1, 3)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 22 [0, 1] (some (0, 2, 2)) 3 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 20], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 12 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_6_23_6 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 23 default).2.2
    EM_6_23_6.1 true (samePerms.contains EM_6_23_6.1) EM_6_23_6.2.1 EM_6_23_6.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_6_23 : List PEnt := [EM_6_23_0, EM_6_23_1, EM_6_23_2, EM_6_23_3, EM_6_23_4, EM_6_23_5, EM_6_23_6]

theorem CM_6_23_ok : covM (Nat.blt 23 survO.length) (survM.getD 6 default).1 (survB.getD 23 default).1 (survM.getD 6 default).2.2
      (survB.getD 23 default).2.2 CM_6_23 = true ∧
    ValidM (survM.getD 6 default).2.2 (survB.getD 23 default).2.2 CM_6_23 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_6_23, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_6_23_0
  · exact VM_6_23_1
  · exact VM_6_23_2
  · exact VM_6_23_3
  · exact VM_6_23_4
  · exact VM_6_23_5
  · exact VM_6_23_6

def EM_6_24_0 : PEnt := ([0, 2, 3, 1, 4], none,
  [.cycle 1 1 [16, 14]])
theorem VM_6_24_0 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 24 default).2.2
    EM_6_24_0.1 true (samePerms.contains EM_6_24_0.1) EM_6_24_0.2.1 EM_6_24_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_24_1 : PEnt := ([2, 0, 3, 4, 1], none,
  [.cycle 1 1 [14, 12]])
theorem VM_6_24_1 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 24 default).2.2
    EM_6_24_1.1 true (samePerms.contains EM_6_24_1.1) EM_6_24_1.2.1 EM_6_24_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_24_2 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_24_2 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 24 default).2.2
    EM_6_24_2.1 true (samePerms.contains EM_6_24_2.1) EM_6_24_2.2.1 EM_6_24_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_24_3 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_24_3 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 24 default).2.2
    EM_6_24_3.1 true (samePerms.contains EM_6_24_3.1) EM_6_24_3.2.1 EM_6_24_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_24_4 : PEnt := ([2, 3, 0, 4, 1], none,
  [.cycle 1 1 [14, 12]])
theorem VM_6_24_4 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 24 default).2.2
    EM_6_24_4.1 true (samePerms.contains EM_6_24_4.1) EM_6_24_4.2.1 EM_6_24_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_6_24 : List PEnt := [EM_6_24_0, EM_6_24_1, EM_6_24_2, EM_6_24_3, EM_6_24_4]

theorem CM_6_24_ok : covM (Nat.blt 24 survO.length) (survM.getD 6 default).1 (survB.getD 24 default).1 (survM.getD 6 default).2.2
      (survB.getD 24 default).2.2 CM_6_24 = true ∧
    ValidM (survM.getD 6 default).2.2 (survB.getD 24 default).2.2 CM_6_24 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_6_24, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact VM_6_24_0
  · exact VM_6_24_1
  · exact VM_6_24_2
  · exact VM_6_24_3
  · exact VM_6_24_4

end P20.E138
