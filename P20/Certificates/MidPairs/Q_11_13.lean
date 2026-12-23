module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_11_28_0 : PEnt := ([0, 3, 2, 1, 4], none,
  [.signedAdd 12 [0, 2] (some (3, 1, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 14 [0, 2] (some (0, 4, 3)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 19 [0, 2] (some (0, 2, 2)) 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 14 [0, 3] (some (0, 4, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 14]]⟩⟩])
theorem VM_11_28_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 28 default).2.2
    EM_11_28_0.1 true (samePerms.contains EM_11_28_0.1) EM_11_28_0.2.1 EM_11_28_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_28_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_28_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 28 default).2.2
    EM_11_28_1.1 true (samePerms.contains EM_11_28_1.1) EM_11_28_1.2.1 EM_11_28_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_28_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_28_2 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 28 default).2.2
    EM_11_28_2.1 true (samePerms.contains EM_11_28_2.1) EM_11_28_2.2.1 EM_11_28_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_28 : List PEnt := [EM_11_28_0, EM_11_28_1, EM_11_28_2]

theorem CM_11_28_ok : covM (Nat.blt 28 survO.length) (survM.getD 11 default).1 (survB.getD 28 default).1 (survM.getD 11 default).2.2
      (survB.getD 28 default).2.2 CM_11_28 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 28 default).2.2 CM_11_28 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_28, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_11_28_0
  · exact VM_11_28_1
  · exact VM_11_28_2

def EM_11_29_0 : PEnt := ([1, 2, 3, 0, 4], none,
  [.cycle 1 1 [14, 12]])
theorem VM_11_29_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 29 default).2.2
    EM_11_29_0.1 true (samePerms.contains EM_11_29_0.1) EM_11_29_0.2.1 EM_11_29_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_29_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [20, 18]])
theorem VM_11_29_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 29 default).2.2
    EM_11_29_1.1 true (samePerms.contains EM_11_29_1.1) EM_11_29_1.2.1 EM_11_29_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_29_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 4 [0, 1] (some (0, 1, 2)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[1], []]⟩, ⟨[1, 0], [[], [2, 5]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_29_2 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 29 default).2.2
    EM_11_29_2.1 true (samePerms.contains EM_11_29_2.1) EM_11_29_2.2.1 EM_11_29_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_29_3 : PEnt := ([4, 3, 0, 2, 1], none,
  [.cycle 1 1 [14, 12]])
theorem VM_11_29_3 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 29 default).2.2
    EM_11_29_3.1 true (samePerms.contains EM_11_29_3.1) EM_11_29_3.2.1 EM_11_29_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_29 : List PEnt := [EM_11_29_0, EM_11_29_1, EM_11_29_2, EM_11_29_3]

theorem CM_11_29_ok : covM (Nat.blt 29 survO.length) (survM.getD 11 default).1 (survB.getD 29 default).1 (survM.getD 11 default).2.2
      (survB.getD 29 default).2.2 CM_11_29 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 29 default).2.2 CM_11_29 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_29, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact VM_11_29_0
  · exact VM_11_29_1
  · exact VM_11_29_2
  · exact VM_11_29_3

def EM_11_30_0 : PEnt := ([1, 2, 3, 0, 4], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_30_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 30 default).2.2
    EM_11_30_0.1 true (samePerms.contains EM_11_30_0.1) EM_11_30_0.2.1 EM_11_30_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_30_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_30_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 30 default).2.2
    EM_11_30_1.1 true (samePerms.contains EM_11_30_1.1) EM_11_30_1.2.1 EM_11_30_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_30_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_30_2 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 30 default).2.2
    EM_11_30_2.1 true (samePerms.contains EM_11_30_2.1) EM_11_30_2.2.1 EM_11_30_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_30 : List PEnt := [EM_11_30_0, EM_11_30_1, EM_11_30_2]

theorem CM_11_30_ok : covM (Nat.blt 30 survO.length) (survM.getD 11 default).1 (survB.getD 30 default).1 (survM.getD 11 default).2.2
      (survB.getD 30 default).2.2 CM_11_30 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 30 default).2.2 CM_11_30 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_30, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_11_30_0
  · exact VM_11_30_1
  · exact VM_11_30_2

end P20.E138
