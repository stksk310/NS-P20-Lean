module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_2_15_0 : PEnt := ([1, 0, 2, 3, 4], none,
  [.signedAdd 10 [0, 1] none 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 14 [0, 1] (some (0, 2, 3)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 19 [0, 1] (some (0, 2, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 10 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 12]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_15_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 15 default).2.2
    EM_2_15_0.1 true (samePerms.contains EM_2_15_0.1) EM_2_15_0.2.1 EM_2_15_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_15_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_15_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 15 default).2.2
    EM_2_15_1.1 true (samePerms.contains EM_2_15_1.1) EM_2_15_1.2.1 EM_2_15_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_15_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_15_2 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 15 default).2.2
    EM_2_15_2.1 true (samePerms.contains EM_2_15_2.1) EM_2_15_2.2.1 EM_2_15_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_15 : List PEnt := [EM_2_15_0, EM_2_15_1, EM_2_15_2]

theorem CM_2_15_ok : covM (Nat.blt 15 survO.length) (survM.getD 2 default).1 (survB.getD 15 default).1 (survM.getD 2 default).2.2
      (survB.getD 15 default).2.2 CM_2_15 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 15 default).2.2 CM_2_15 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_15, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_2_15_0
  · exact VM_2_15_1
  · exact VM_2_15_2

def EM_2_16_0 : PEnt := ([1, 0, 2, 3, 4], none,
  [.signedAdd 10 [0, 1] none 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 18 [0, 1] (some (0, 2, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 10 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 12]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_16_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 16 default).2.2
    EM_2_16_0.1 true (samePerms.contains EM_2_16_0.1) EM_2_16_0.2.1 EM_2_16_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_16_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_16_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 16 default).2.2
    EM_2_16_1.1 true (samePerms.contains EM_2_16_1.1) EM_2_16_1.2.1 EM_2_16_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_16_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_16_2 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 16 default).2.2
    EM_2_16_2.1 true (samePerms.contains EM_2_16_2.1) EM_2_16_2.2.1 EM_2_16_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_16 : List PEnt := [EM_2_16_0, EM_2_16_1, EM_2_16_2]

theorem CM_2_16_ok : covM (Nat.blt 16 survO.length) (survM.getD 2 default).1 (survB.getD 16 default).1 (survM.getD 2 default).2.2
      (survB.getD 16 default).2.2 CM_2_16 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 16 default).2.2 CM_2_16 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_16, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_2_16_0
  · exact VM_2_16_1
  · exact VM_2_16_2

def EM_2_17_0 : PEnt := ([1, 0, 2, 3, 4], none,
  [.signedAdd 10 [0, 1] none 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 19 [0, 1] (some (0, 2, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 10 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 12]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_17_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 17 default).2.2
    EM_2_17_0.1 true (samePerms.contains EM_2_17_0.1) EM_2_17_0.2.1 EM_2_17_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_17_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_17_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 17 default).2.2
    EM_2_17_1.1 true (samePerms.contains EM_2_17_1.1) EM_2_17_1.2.1 EM_2_17_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_17_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_17_2 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 17 default).2.2
    EM_2_17_2.1 true (samePerms.contains EM_2_17_2.1) EM_2_17_2.2.1 EM_2_17_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_17 : List PEnt := [EM_2_17_0, EM_2_17_1, EM_2_17_2]

theorem CM_2_17_ok : covM (Nat.blt 17 survO.length) (survM.getD 2 default).1 (survB.getD 17 default).1 (survM.getD 2 default).2.2
      (survB.getD 17 default).2.2 CM_2_17 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 17 default).2.2 CM_2_17 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_17, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_2_17_0
  · exact VM_2_17_1
  · exact VM_2_17_2

def EM_2_18_0 : PEnt := ([1, 0, 2, 3, 4], none,
  [.signedAdd 10 [0, 1] none 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 19 [0, 1] (some (0, 2, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 10 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 12]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_18_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 18 default).2.2
    EM_2_18_0.1 true (samePerms.contains EM_2_18_0.1) EM_2_18_0.2.1 EM_2_18_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_18_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_18_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 18 default).2.2
    EM_2_18_1.1 true (samePerms.contains EM_2_18_1.1) EM_2_18_1.2.1 EM_2_18_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_18_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [21, 19]])
theorem VM_2_18_2 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 18 default).2.2
    EM_2_18_2.1 true (samePerms.contains EM_2_18_2.1) EM_2_18_2.2.1 EM_2_18_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_18 : List PEnt := [EM_2_18_0, EM_2_18_1, EM_2_18_2]

theorem CM_2_18_ok : covM (Nat.blt 18 survO.length) (survM.getD 2 default).1 (survB.getD 18 default).1 (survM.getD 2 default).2.2
      (survB.getD 18 default).2.2 CM_2_18 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 18 default).2.2 CM_2_18 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_18, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_2_18_0
  · exact VM_2_18_1
  · exact VM_2_18_2

end P20.E138
