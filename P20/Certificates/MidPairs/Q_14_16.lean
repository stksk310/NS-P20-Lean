module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_14_29_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [24, 22]])
theorem VM_14_29_0 : checkPairCase (survM.getD 14 default).2.2 (survB.getD 29 default).2.2
    EM_14_29_0.1 true (samePerms.contains EM_14_29_0.1) EM_14_29_0.2.1 EM_14_29_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_14_29_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_14_29_1 : checkPairCase (survM.getD 14 default).2.2 (survB.getD 29 default).2.2
    EM_14_29_1.1 true (samePerms.contains EM_14_29_1.1) EM_14_29_1.2.1 EM_14_29_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_14_29_2 : PEnt := ([4, 3, 0, 2, 1], none,
  [.cycle 1 1 [14, 12]])
theorem VM_14_29_2 : checkPairCase (survM.getD 14 default).2.2 (survB.getD 29 default).2.2
    EM_14_29_2.1 true (samePerms.contains EM_14_29_2.1) EM_14_29_2.2.1 EM_14_29_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_14_29 : List PEnt := [EM_14_29_0, EM_14_29_1, EM_14_29_2]

theorem CM_14_29_ok : covM (Nat.blt 29 survO.length) (survM.getD 14 default).1 (survB.getD 29 default).1 (survM.getD 14 default).2.2
      (survB.getD 29 default).2.2 CM_14_29 = true ∧
    ValidM (survM.getD 14 default).2.2 (survB.getD 29 default).2.2 CM_14_29 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_14_29, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_14_29_0
  · exact VM_14_29_1
  · exact VM_14_29_2

def EM_14_30_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 3 [0, 1] (some (4, 1, 2)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_14_30_0 : checkPairCase (survM.getD 14 default).2.2 (survB.getD 30 default).2.2
    EM_14_30_0.1 true (samePerms.contains EM_14_30_0.1) EM_14_30_0.2.1 EM_14_30_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_14_30_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_14_30_1 : checkPairCase (survM.getD 14 default).2.2 (survB.getD 30 default).2.2
    EM_14_30_1.1 true (samePerms.contains EM_14_30_1.1) EM_14_30_1.2.1 EM_14_30_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_14_30_2 : PEnt := ([4, 3, 0, 2, 1], none,
  [.signedAdd 12 [0, 1] none 2 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 19 [0, 1] (some (0, 4, 2)) 4 11 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 16 [0, 2] (some (0, 1, 3)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [3]]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 19 [0, 2] (some (0, 3, 2)) 4 11 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [3]]⟩, ⟨(some 1), 3, 65, [[]]⟩],
    .signedEnd 19 [0, 3] (some (0, 4, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [6, 22]]⟩⟩])
theorem VM_14_30_2 : checkPairCase (survM.getD 14 default).2.2 (survB.getD 30 default).2.2
    EM_14_30_2.1 true (samePerms.contains EM_14_30_2.1) EM_14_30_2.2.1 EM_14_30_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_14_30 : List PEnt := [EM_14_30_0, EM_14_30_1, EM_14_30_2]

theorem CM_14_30_ok : covM (Nat.blt 30 survO.length) (survM.getD 14 default).1 (survB.getD 30 default).1 (survM.getD 14 default).2.2
      (survB.getD 30 default).2.2 CM_14_30 = true ∧
    ValidM (survM.getD 14 default).2.2 (survB.getD 30 default).2.2 CM_14_30 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_14_30, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_14_30_0
  · exact VM_14_30_1
  · exact VM_14_30_2

def EM_14_31_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 3 [0, 1] (some (4, 1, 2)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_14_31_0 : checkPairCase (survM.getD 14 default).2.2 (survB.getD 31 default).2.2
    EM_14_31_0.1 true (samePerms.contains EM_14_31_0.1) EM_14_31_0.2.1 EM_14_31_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_14_31_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 3 [0, 1] (some (4, 2, 2)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_14_31_1 : checkPairCase (survM.getD 14 default).2.2 (survB.getD 31 default).2.2
    EM_14_31_1.1 true (samePerms.contains EM_14_31_1.1) EM_14_31_1.2.1 EM_14_31_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_14_31_2 : PEnt := ([4, 3, 0, 2, 1], none,
  [.signedAdd 12 [0, 1] none 2 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 19 [0, 1] (some (0, 4, 2)) 4 10 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 14 [0, 2] (some (0, 4, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [3]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 19 [0, 2] (some (0, 3, 2)) 4 10 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [3]]⟩, ⟨(some 1), 3, 65, [[]]⟩],
    .signedEnd 19 [0, 3] (some (0, 4, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [6, 20]]⟩⟩])
theorem VM_14_31_2 : checkPairCase (survM.getD 14 default).2.2 (survB.getD 31 default).2.2
    EM_14_31_2.1 true (samePerms.contains EM_14_31_2.1) EM_14_31_2.2.1 EM_14_31_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_14_31 : List PEnt := [EM_14_31_0, EM_14_31_1, EM_14_31_2]

theorem CM_14_31_ok : covM (Nat.blt 31 survO.length) (survM.getD 14 default).1 (survB.getD 31 default).1 (survM.getD 14 default).2.2
      (survB.getD 31 default).2.2 CM_14_31 = true ∧
    ValidM (survM.getD 14 default).2.2 (survB.getD 31 default).2.2 CM_14_31 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_14_31, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_14_31_0
  · exact VM_14_31_1
  · exact VM_14_31_2

end P20.E138
