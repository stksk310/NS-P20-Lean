module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_2_11_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_11_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 11 default).2.2
    EM_2_11_0.1 true (samePerms.contains EM_2_11_0.1) EM_2_11_0.2.1 EM_2_11_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_11_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 2, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_11_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 11 default).2.2
    EM_2_11_1.1 true (samePerms.contains EM_2_11_1.1) EM_2_11_1.2.1 EM_2_11_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_11_2 : PEnt := ([4, 0, 2, 1, 3], none,
  [.signedAdd 12 [0, 1] (some (0, 3, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 12 [0, 2] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 12]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_11_2 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 11 default).2.2
    EM_2_11_2.1 true (samePerms.contains EM_2_11_2.1) EM_2_11_2.2.1 EM_2_11_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_11 : List PEnt := [EM_2_11_0, EM_2_11_1, EM_2_11_2]

theorem CM_2_11_ok : covM (Nat.blt 11 survO.length) (survM.getD 2 default).1 (survB.getD 11 default).1 (survM.getD 2 default).2.2
      (survB.getD 11 default).2.2 CM_2_11 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 11 default).2.2 CM_2_11 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_11, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_2_11_0
  · exact VM_2_11_1
  · exact VM_2_11_2

def EM_2_12_0 : PEnt := ([1, 0, 2, 3, 4], none,
  [.signedAdd 10 [0, 1] none 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 18 [0, 1] (some (0, 2, 2)) 2 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 10 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 12]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_12_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 12 default).2.2
    EM_2_12_0.1 true (samePerms.contains EM_2_12_0.1) EM_2_12_0.2.1 EM_2_12_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_12_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_12_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 12 default).2.2
    EM_2_12_1.1 true (samePerms.contains EM_2_12_1.1) EM_2_12_1.2.1 EM_2_12_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_12_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_12_2 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 12 default).2.2
    EM_2_12_2.1 true (samePerms.contains EM_2_12_2.1) EM_2_12_2.2.1 EM_2_12_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_12 : List PEnt := [EM_2_12_0, EM_2_12_1, EM_2_12_2]

theorem CM_2_12_ok : covM (Nat.blt 12 survO.length) (survM.getD 2 default).1 (survB.getD 12 default).1 (survM.getD 2 default).2.2
      (survB.getD 12 default).2.2 CM_2_12 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 12 default).2.2 CM_2_12 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_12, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_2_12_0
  · exact VM_2_12_1
  · exact VM_2_12_2

def EM_2_13_0 : PEnt := ([1, 0, 2, 3, 4], none,
  [.signedAdd 10 [0, 1] none 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 14 [0, 1] (some (0, 2, 3)) 2 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 19 [0, 1] (some (0, 2, 2)) 2 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 10 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 12]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_13_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 13 default).2.2
    EM_2_13_0.1 true (samePerms.contains EM_2_13_0.1) EM_2_13_0.2.1 EM_2_13_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_13_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_13_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 13 default).2.2
    EM_2_13_1.1 true (samePerms.contains EM_2_13_1.1) EM_2_13_1.2.1 EM_2_13_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_13_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_13_2 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 13 default).2.2
    EM_2_13_2.1 true (samePerms.contains EM_2_13_2.1) EM_2_13_2.2.1 EM_2_13_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_13 : List PEnt := [EM_2_13_0, EM_2_13_1, EM_2_13_2]

theorem CM_2_13_ok : covM (Nat.blt 13 survO.length) (survM.getD 2 default).1 (survB.getD 13 default).1 (survM.getD 2 default).2.2
      (survB.getD 13 default).2.2 CM_2_13 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 13 default).2.2 CM_2_13 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_13, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_2_13_0
  · exact VM_2_13_1
  · exact VM_2_13_2

def EM_2_14_0 : PEnt := ([1, 0, 2, 3, 4], none,
  [.signedAdd 10 [0, 1] none 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 18 [0, 1] (some (0, 2, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 10 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 12]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_14_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 14 default).2.2
    EM_2_14_0.1 true (samePerms.contains EM_2_14_0.1) EM_2_14_0.2.1 EM_2_14_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_14_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_14_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 14 default).2.2
    EM_2_14_1.1 true (samePerms.contains EM_2_14_1.1) EM_2_14_1.2.1 EM_2_14_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_14_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_14_2 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 14 default).2.2
    EM_2_14_2.1 true (samePerms.contains EM_2_14_2.1) EM_2_14_2.2.1 EM_2_14_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_14 : List PEnt := [EM_2_14_0, EM_2_14_1, EM_2_14_2]

theorem CM_2_14_ok : covM (Nat.blt 14 survO.length) (survM.getD 2 default).1 (survB.getD 14 default).1 (survM.getD 2 default).2.2
      (survB.getD 14 default).2.2 CM_2_14 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 14 default).2.2 CM_2_14 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_14, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_2_14_0
  · exact VM_2_14_1
  · exact VM_2_14_2

end P20.E138
