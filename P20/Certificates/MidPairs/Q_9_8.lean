module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_9_27_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 13 [0, 1] (some (4, 3, 0)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 4 [0, 3] (some (3, 1, 0)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 5 [0, 3] (some (3, 0, 2)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩])
theorem VM_9_27_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 27 default).2.2
    EM_9_27_0.1 true (samePerms.contains EM_9_27_0.1) EM_9_27_0.2.1 EM_9_27_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_27_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_27_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 27 default).2.2
    EM_9_27_1.1 true (samePerms.contains EM_9_27_1.1) EM_9_27_1.2.1 EM_9_27_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_27_2 : PEnt := ([2, 3, 0, 4, 1], none,
  [.signedAdd 10 [0, 1] (some (4, 3, 3)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 12 [0, 1] (some (0, 2, 3)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 14 [0, 1] (some (0, 2, 3)) 3 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 15 [0, 1] (some (4, 2, 2)) 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 10 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩])
theorem VM_9_27_2 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 27 default).2.2
    EM_9_27_2.1 true (samePerms.contains EM_9_27_2.1) EM_9_27_2.2.1 EM_9_27_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_27 : List PEnt := [EM_9_27_0, EM_9_27_1, EM_9_27_2]

theorem CM_9_27_ok : covM (Nat.blt 27 survO.length) (survM.getD 9 default).1 (survB.getD 27 default).1 (survM.getD 9 default).2.2
      (survB.getD 27 default).2.2 CM_9_27 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 27 default).2.2 CM_9_27 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_27, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_9_27_0
  · exact VM_9_27_1
  · exact VM_9_27_2

def EM_9_28_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 13 [0, 1] (some (4, 3, 0)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 4 [0, 3] (some (3, 1, 0)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 5 [0, 3] (some (3, 0, 2)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩])
theorem VM_9_28_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 28 default).2.2
    EM_9_28_0.1 true (samePerms.contains EM_9_28_0.1) EM_9_28_0.2.1 EM_9_28_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_28_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_28_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 28 default).2.2
    EM_9_28_1.1 true (samePerms.contains EM_9_28_1.1) EM_9_28_1.2.1 EM_9_28_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_28_2 : PEnt := ([2, 3, 0, 4, 1], none,
  [.signedAdd 10 [0, 1] (some (4, 3, 3)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 12 [0, 1] (some (0, 2, 3)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 14 [0, 1] (some (0, 2, 3)) 3 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 15 [0, 1] (some (4, 2, 2)) 4 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 10 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩])
theorem VM_9_28_2 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 28 default).2.2
    EM_9_28_2.1 true (samePerms.contains EM_9_28_2.1) EM_9_28_2.2.1 EM_9_28_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_28 : List PEnt := [EM_9_28_0, EM_9_28_1, EM_9_28_2]

theorem CM_9_28_ok : covM (Nat.blt 28 survO.length) (survM.getD 9 default).1 (survB.getD 28 default).1 (survM.getD 9 default).2.2
      (survB.getD 28 default).2.2 CM_9_28 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 28 default).2.2 CM_9_28 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_28, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_9_28_0
  · exact VM_9_28_1
  · exact VM_9_28_2

def EM_9_29_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [20, 18]])
theorem VM_9_29_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 29 default).2.2
    EM_9_29_0.1 true (samePerms.contains EM_9_29_0.1) EM_9_29_0.2.1 EM_9_29_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_29_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_29_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 29 default).2.2
    EM_9_29_1.1 true (samePerms.contains EM_9_29_1.1) EM_9_29_1.2.1 EM_9_29_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_29 : List PEnt := [EM_9_29_0, EM_9_29_1]

theorem CM_9_29_ok : covM (Nat.blt 29 survO.length) (survM.getD 9 default).1 (survB.getD 29 default).1 (survM.getD 9 default).2.2
      (survB.getD 29 default).2.2 CM_9_29 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 29 default).2.2 CM_9_29 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_29, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_9_29_0
  · exact VM_9_29_1

def EM_9_30_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_30_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 30 default).2.2
    EM_9_30_0.1 true (samePerms.contains EM_9_30_0.1) EM_9_30_0.2.1 EM_9_30_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_30_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_30_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 30 default).2.2
    EM_9_30_1.1 true (samePerms.contains EM_9_30_1.1) EM_9_30_1.2.1 EM_9_30_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_30 : List PEnt := [EM_9_30_0, EM_9_30_1]

theorem CM_9_30_ok : covM (Nat.blt 30 survO.length) (survM.getD 9 default).1 (survB.getD 30 default).1 (survM.getD 9 default).2.2
      (survB.getD 30 default).2.2 CM_9_30 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 30 default).2.2 CM_9_30 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_30, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_9_30_0
  · exact VM_9_30_1

def EM_9_31_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_31_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 31 default).2.2
    EM_9_31_0.1 true (samePerms.contains EM_9_31_0.1) EM_9_31_0.2.1 EM_9_31_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_31_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_31_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 31 default).2.2
    EM_9_31_1.1 true (samePerms.contains EM_9_31_1.1) EM_9_31_1.2.1 EM_9_31_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_31 : List PEnt := [EM_9_31_0, EM_9_31_1]

theorem CM_9_31_ok : covM (Nat.blt 31 survO.length) (survM.getD 9 default).1 (survB.getD 31 default).1 (survM.getD 9 default).2.2
      (survB.getD 31 default).2.2 CM_9_31 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 31 default).2.2 CM_9_31 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_31, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_9_31_0
  · exact VM_9_31_1

end P20.E138
