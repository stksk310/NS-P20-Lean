module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_10_14_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_10_14_0 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 14 default).2.2
    EM_10_14_0.1 true (samePerms.contains EM_10_14_0.1) EM_10_14_0.2.1 EM_10_14_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_10_14_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_10_14_1 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 14 default).2.2
    EM_10_14_1.1 true (samePerms.contains EM_10_14_1.1) EM_10_14_1.2.1 EM_10_14_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_10_14 : List PEnt := [EM_10_14_0, EM_10_14_1]

theorem CM_10_14_ok : covM (Nat.blt 14 survO.length) (survM.getD 10 default).1 (survB.getD 14 default).1 (survM.getD 10 default).2.2
      (survB.getD 14 default).2.2 CM_10_14 = true ∧
    ValidM (survM.getD 10 default).2.2 (survB.getD 14 default).2.2 CM_10_14 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_10_14, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_10_14_0
  · exact VM_10_14_1

def EM_10_15_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_10_15_0 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 15 default).2.2
    EM_10_15_0.1 true (samePerms.contains EM_10_15_0.1) EM_10_15_0.2.1 EM_10_15_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_10_15_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_10_15_1 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 15 default).2.2
    EM_10_15_1.1 true (samePerms.contains EM_10_15_1.1) EM_10_15_1.2.1 EM_10_15_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_10_15 : List PEnt := [EM_10_15_0, EM_10_15_1]

theorem CM_10_15_ok : covM (Nat.blt 15 survO.length) (survM.getD 10 default).1 (survB.getD 15 default).1 (survM.getD 10 default).2.2
      (survB.getD 15 default).2.2 CM_10_15 = true ∧
    ValidM (survM.getD 10 default).2.2 (survB.getD 15 default).2.2 CM_10_15 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_10_15, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_10_15_0
  · exact VM_10_15_1

def EM_10_16_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_10_16_0 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 16 default).2.2
    EM_10_16_0.1 true (samePerms.contains EM_10_16_0.1) EM_10_16_0.2.1 EM_10_16_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_10_16_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_10_16_1 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 16 default).2.2
    EM_10_16_1.1 true (samePerms.contains EM_10_16_1.1) EM_10_16_1.2.1 EM_10_16_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_10_16 : List PEnt := [EM_10_16_0, EM_10_16_1]

theorem CM_10_16_ok : covM (Nat.blt 16 survO.length) (survM.getD 10 default).1 (survB.getD 16 default).1 (survM.getD 10 default).2.2
      (survB.getD 16 default).2.2 CM_10_16 = true ∧
    ValidM (survM.getD 10 default).2.2 (survB.getD 16 default).2.2 CM_10_16 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_10_16, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_10_16_0
  · exact VM_10_16_1

def EM_10_17_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_10_17_0 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 17 default).2.2
    EM_10_17_0.1 true (samePerms.contains EM_10_17_0.1) EM_10_17_0.2.1 EM_10_17_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_10_17_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_10_17_1 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 17 default).2.2
    EM_10_17_1.1 true (samePerms.contains EM_10_17_1.1) EM_10_17_1.2.1 EM_10_17_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_10_17 : List PEnt := [EM_10_17_0, EM_10_17_1]

theorem CM_10_17_ok : covM (Nat.blt 17 survO.length) (survM.getD 10 default).1 (survB.getD 17 default).1 (survM.getD 10 default).2.2
      (survB.getD 17 default).2.2 CM_10_17 = true ∧
    ValidM (survM.getD 10 default).2.2 (survB.getD 17 default).2.2 CM_10_17 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_10_17, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_10_17_0
  · exact VM_10_17_1

def EM_10_18_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [21, 19]])
theorem VM_10_18_0 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 18 default).2.2
    EM_10_18_0.1 true (samePerms.contains EM_10_18_0.1) EM_10_18_0.2.1 EM_10_18_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_10_18_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_10_18_1 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 18 default).2.2
    EM_10_18_1.1 true (samePerms.contains EM_10_18_1.1) EM_10_18_1.2.1 EM_10_18_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_10_18 : List PEnt := [EM_10_18_0, EM_10_18_1]

theorem CM_10_18_ok : covM (Nat.blt 18 survO.length) (survM.getD 10 default).1 (survB.getD 18 default).1 (survM.getD 10 default).2.2
      (survB.getD 18 default).2.2 CM_10_18 = true ∧
    ValidM (survM.getD 10 default).2.2 (survB.getD 18 default).2.2 CM_10_18 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_10_18, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_10_18_0
  · exact VM_10_18_1

end P20.E138
