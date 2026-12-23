module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_0_28_0 : PEnt := ([2, 0, 4, 3, 1], none,
  [.signedAdd 12 [0, 1] (some (3, 1, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 17 [0, 1] none ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 20], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 10]]⟩⟩])
theorem VM_0_28_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 28 default).2.2
    EM_0_28_0.1 true (samePerms.contains EM_0_28_0.1) EM_0_28_0.2.1 EM_0_28_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_28_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 12 [0, 1] (some (3, 1, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 15 [0, 1] (some (2, 4, 0)) 4 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 19], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 15 [0, 1] (some (0, 1, 3)) 1 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 10]]⟩⟩ [⟨(some 0), 2, 63, [[]]⟩],
    .signedEnd 6 [0, 2] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_0_28_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 28 default).2.2
    EM_0_28_1.1 true (samePerms.contains EM_0_28_1.1) EM_0_28_1.2.1 EM_0_28_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_28_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 12 [0, 1] (some (3, 4, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 17 [0, 1] (some (3, 1, 2)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 14]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 6 [0, 2] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_0_28_2 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 28 default).2.2
    EM_0_28_2.1 true (samePerms.contains EM_0_28_2.1) EM_0_28_2.2.1 EM_0_28_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_28_3 : PEnt := ([2, 3, 0, 4, 1], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_28_3 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 28 default).2.2
    EM_0_28_3.1 true (samePerms.contains EM_0_28_3.1) EM_0_28_3.2.1 EM_0_28_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_28_4 : PEnt := ([3, 0, 4, 1, 2], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_28_4 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 28 default).2.2
    EM_0_28_4.1 true (samePerms.contains EM_0_28_4.1) EM_0_28_4.2.1 EM_0_28_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_28_5 : PEnt := ([3, 0, 4, 2, 1], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_28_5 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 28 default).2.2
    EM_0_28_5.1 true (samePerms.contains EM_0_28_5.1) EM_0_28_5.2.1 EM_0_28_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_28 : List PEnt := [EM_0_28_0, EM_0_28_1, EM_0_28_2, EM_0_28_3, EM_0_28_4, EM_0_28_5]

theorem CM_0_28_ok : covM (Nat.blt 28 survO.length) (survM.getD 0 default).1 (survB.getD 28 default).1 (survM.getD 0 default).2.2
      (survB.getD 28 default).2.2 CM_0_28 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 28 default).2.2 CM_0_28 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_28, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_0_28_0
  · exact VM_0_28_1
  · exact VM_0_28_2
  · exact VM_0_28_3
  · exact VM_0_28_4
  · exact VM_0_28_5

def EM_0_29_0 : PEnt := ([1, 0, 4, 3, 2], none,
  [.cycle 1 1 [24, 22]])
theorem VM_0_29_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 29 default).2.2
    EM_0_29_0.1 true (samePerms.contains EM_0_29_0.1) EM_0_29_0.2.1 EM_0_29_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_29_1 : PEnt := ([2, 0, 4, 3, 1], none,
  [.cycle 1 1 [24, 22]])
theorem VM_0_29_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 29 default).2.2
    EM_0_29_1.1 true (samePerms.contains EM_0_29_1.1) EM_0_29_1.2.1 EM_0_29_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_29_2 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_29_2 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 29 default).2.2
    EM_0_29_2.1 true (samePerms.contains EM_0_29_2.1) EM_0_29_2.2.1 EM_0_29_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_29_3 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 4, 2)) 3 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 8 [0, 1] (some (3, 4, 2)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 12 [0, 1] (some (3, 4, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 17 [0, 1] (some (0, 2, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 13]]⟩⟩])
theorem VM_0_29_3 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 29 default).2.2
    EM_0_29_3.1 true (samePerms.contains EM_0_29_3.1) EM_0_29_3.2.1 EM_0_29_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_29_4 : PEnt := ([4, 3, 0, 2, 1], none,
  [.cycle 1 1 [22, 20]])
theorem VM_0_29_4 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 29 default).2.2
    EM_0_29_4.1 true (samePerms.contains EM_0_29_4.1) EM_0_29_4.2.1 EM_0_29_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_29 : List PEnt := [EM_0_29_0, EM_0_29_1, EM_0_29_2, EM_0_29_3, EM_0_29_4]

theorem CM_0_29_ok : covM (Nat.blt 29 survO.length) (survM.getD 0 default).1 (survB.getD 29 default).1 (survM.getD 0 default).2.2
      (survB.getD 29 default).2.2 CM_0_29 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 29 default).2.2 CM_0_29 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_29, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact VM_0_29_0
  · exact VM_0_29_1
  · exact VM_0_29_2
  · exact VM_0_29_3
  · exact VM_0_29_4

end P20.E138
