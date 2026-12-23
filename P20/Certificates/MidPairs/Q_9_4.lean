module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_9_11_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_11_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 11 default).2.2
    EM_9_11_0.1 true (samePerms.contains EM_9_11_0.1) EM_9_11_0.2.1 EM_9_11_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_11_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_11_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 11 default).2.2
    EM_9_11_1.1 true (samePerms.contains EM_9_11_1.1) EM_9_11_1.2.1 EM_9_11_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_11_2 : PEnt := ([3, 2, 0, 4, 1], none,
  [.signedAdd 10 [0, 1] (some (4, 2, 3)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 13 [0, 1] (some (0, 1, 3)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 19 [0, 1] (some (0, 2, 2)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 10 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩])
theorem VM_9_11_2 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 11 default).2.2
    EM_9_11_2.1 true (samePerms.contains EM_9_11_2.1) EM_9_11_2.2.1 EM_9_11_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_11 : List PEnt := [EM_9_11_0, EM_9_11_1, EM_9_11_2]

theorem CM_9_11_ok : covM (Nat.blt 11 survO.length) (survM.getD 9 default).1 (survB.getD 11 default).1 (survM.getD 9 default).2.2
      (survB.getD 11 default).2.2 CM_9_11 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 11 default).2.2 CM_9_11 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_11, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_9_11_0
  · exact VM_9_11_1
  · exact VM_9_11_2

def EM_9_12_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 4 [0, 1] (some (0, 3, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_12_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 12 default).2.2
    EM_9_12_0.1 true (samePerms.contains EM_9_12_0.1) EM_9_12_0.2.1 EM_9_12_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_12_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 4 [0, 1] (some (0, 4, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_12_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 12 default).2.2
    EM_9_12_1.1 true (samePerms.contains EM_9_12_1.1) EM_9_12_1.2.1 EM_9_12_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_12_2 : PEnt := ([4, 2, 0, 1, 3], none,
  [.signedAdd 10 [0, 1] (some (3, 1, 3)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 15 [0, 1] none 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 15 [0, 1] (some (2, 3, 2)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 12 [0, 2] (some (0, 4, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 14]]⟩⟩])
theorem VM_9_12_2 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 12 default).2.2
    EM_9_12_2.1 true (samePerms.contains EM_9_12_2.1) EM_9_12_2.2.1 EM_9_12_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_12 : List PEnt := [EM_9_12_0, EM_9_12_1, EM_9_12_2]

theorem CM_9_12_ok : covM (Nat.blt 12 survO.length) (survM.getD 9 default).1 (survB.getD 12 default).1 (survM.getD 9 default).2.2
      (survB.getD 12 default).2.2 CM_9_12 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 12 default).2.2 CM_9_12 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_12, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_9_12_0
  · exact VM_9_12_1
  · exact VM_9_12_2

def EM_9_13_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 4 [0, 1] (some (0, 3, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_13_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 13 default).2.2
    EM_9_13_0.1 true (samePerms.contains EM_9_13_0.1) EM_9_13_0.2.1 EM_9_13_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_13_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 4 [0, 1] (some (0, 4, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_13_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 13 default).2.2
    EM_9_13_1.1 true (samePerms.contains EM_9_13_1.1) EM_9_13_1.2.1 EM_9_13_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_13_2 : PEnt := ([4, 2, 0, 1, 3], none,
  [.signedAdd 16 [0, 1] none 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 16 [0, 1] (some (2, 3, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 12 [0, 2] (some (0, 4, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩])
theorem VM_9_13_2 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 13 default).2.2
    EM_9_13_2.1 true (samePerms.contains EM_9_13_2.1) EM_9_13_2.2.1 EM_9_13_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_13 : List PEnt := [EM_9_13_0, EM_9_13_1, EM_9_13_2]

theorem CM_9_13_ok : covM (Nat.blt 13 survO.length) (survM.getD 9 default).1 (survB.getD 13 default).1 (survM.getD 9 default).2.2
      (survB.getD 13 default).2.2 CM_9_13 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 13 default).2.2 CM_9_13 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_13, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_9_13_0
  · exact VM_9_13_1
  · exact VM_9_13_2

def EM_9_14_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 4 [0, 1] (some (0, 3, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_14_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 14 default).2.2
    EM_9_14_0.1 true (samePerms.contains EM_9_14_0.1) EM_9_14_0.2.1 EM_9_14_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_14_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 4 [0, 1] (some (0, 4, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_14_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 14 default).2.2
    EM_9_14_1.1 true (samePerms.contains EM_9_14_1.1) EM_9_14_1.2.1 EM_9_14_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_14_2 : PEnt := ([4, 2, 0, 1, 3], none,
  [.signedAdd 15 [0, 1] none 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 15 [0, 1] (some (2, 3, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 12 [0, 2] (some (0, 4, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩])
theorem VM_9_14_2 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 14 default).2.2
    EM_9_14_2.1 true (samePerms.contains EM_9_14_2.1) EM_9_14_2.2.1 EM_9_14_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_14 : List PEnt := [EM_9_14_0, EM_9_14_1, EM_9_14_2]

theorem CM_9_14_ok : covM (Nat.blt 14 survO.length) (survM.getD 9 default).1 (survB.getD 14 default).1 (survM.getD 9 default).2.2
      (survB.getD 14 default).2.2 CM_9_14 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 14 default).2.2 CM_9_14 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_14, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_9_14_0
  · exact VM_9_14_1
  · exact VM_9_14_2

end P20.E138
