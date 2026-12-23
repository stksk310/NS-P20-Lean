module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_2_27_0 : PEnt := ([0, 4, 2, 1, 3], none,
  [.signedAdd 12 [0, 1] (some (0, 3, 3)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 14 [0, 1] (some (0, 3, 3)) 2 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 17 [0, 1] (some (0, 2, 2)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 18], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 12 [0, 2] (some (0, 3, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 14]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_27_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 27 default).2.2
    EM_2_27_0.1 true (samePerms.contains EM_2_27_0.1) EM_2_27_0.2.1 EM_2_27_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_27_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 2, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 5 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 13 [0, 1] (some (4, 3, 0)) 4 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 5 [0, 3] (some (3, 0, 3)) 0 0 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 5 [0, 3] (some (3, 4, 3)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_2_27_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 27 default).2.2
    EM_2_27_1.1 true (samePerms.contains EM_2_27_1.1) EM_2_27_1.2.1 EM_2_27_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_27_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 5 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_27_2 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 27 default).2.2
    EM_2_27_2.1 true (samePerms.contains EM_2_27_2.1) EM_2_27_2.2.1 EM_2_27_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_27 : List PEnt := [EM_2_27_0, EM_2_27_1, EM_2_27_2]

theorem CM_2_27_ok : covM (Nat.blt 27 survO.length) (survM.getD 2 default).1 (survB.getD 27 default).1 (survM.getD 2 default).2.2
      (survB.getD 27 default).2.2 CM_2_27 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 27 default).2.2 CM_2_27 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_27, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_2_27_0
  · exact VM_2_27_1
  · exact VM_2_27_2

def EM_2_28_0 : PEnt := ([0, 4, 2, 1, 3], none,
  [.signedAdd 12 [0, 1] (some (0, 3, 3)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 14 [0, 1] (some (0, 3, 3)) 2 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 17 [0, 1] (some (0, 2, 2)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 20], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 12 [0, 2] (some (0, 3, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 14]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_28_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 28 default).2.2
    EM_2_28_0.1 true (samePerms.contains EM_2_28_0.1) EM_2_28_0.2.1 EM_2_28_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_28_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 2, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 5 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 13 [0, 1] (some (4, 3, 0)) 4 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 5 [0, 3] (some (3, 0, 3)) 0 0 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 5 [0, 3] (some (3, 4, 3)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_2_28_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 28 default).2.2
    EM_2_28_1.1 true (samePerms.contains EM_2_28_1.1) EM_2_28_1.2.1 EM_2_28_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_28_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 5 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_28_2 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 28 default).2.2
    EM_2_28_2.1 true (samePerms.contains EM_2_28_2.1) EM_2_28_2.2.1 EM_2_28_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_28 : List PEnt := [EM_2_28_0, EM_2_28_1, EM_2_28_2]

theorem CM_2_28_ok : covM (Nat.blt 28 survO.length) (survM.getD 2 default).1 (survB.getD 28 default).1 (survM.getD 2 default).2.2
      (survB.getD 28 default).2.2 CM_2_28 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 28 default).2.2 CM_2_28 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_28, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_2_28_0
  · exact VM_2_28_1
  · exact VM_2_28_2

def EM_2_29_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_29_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 29 default).2.2
    EM_2_29_0.1 true (samePerms.contains EM_2_29_0.1) EM_2_29_0.2.1 EM_2_29_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_29_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [20, 18]])
theorem VM_2_29_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 29 default).2.2
    EM_2_29_1.1 true (samePerms.contains EM_2_29_1.1) EM_2_29_1.2.1 EM_2_29_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_29 : List PEnt := [EM_2_29_0, EM_2_29_1]

theorem CM_2_29_ok : covM (Nat.blt 29 survO.length) (survM.getD 2 default).1 (survB.getD 29 default).1 (survM.getD 2 default).2.2
      (survB.getD 29 default).2.2 CM_2_29 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 29 default).2.2 CM_2_29 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_29, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_2_29_0
  · exact VM_2_29_1

def EM_2_30_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_30_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 30 default).2.2
    EM_2_30_0.1 true (samePerms.contains EM_2_30_0.1) EM_2_30_0.2.1 EM_2_30_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_30_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_30_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 30 default).2.2
    EM_2_30_1.1 true (samePerms.contains EM_2_30_1.1) EM_2_30_1.2.1 EM_2_30_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_30 : List PEnt := [EM_2_30_0, EM_2_30_1]

theorem CM_2_30_ok : covM (Nat.blt 30 survO.length) (survM.getD 2 default).1 (survB.getD 30 default).1 (survM.getD 2 default).2.2
      (survB.getD 30 default).2.2 CM_2_30 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 30 default).2.2 CM_2_30 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_30, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_2_30_0
  · exact VM_2_30_1

def EM_2_31_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 2, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_31_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 31 default).2.2
    EM_2_31_0.1 true (samePerms.contains EM_2_31_0.1) EM_2_31_0.2.1 EM_2_31_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_31_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_31_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 31 default).2.2
    EM_2_31_1.1 true (samePerms.contains EM_2_31_1.1) EM_2_31_1.2.1 EM_2_31_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_31 : List PEnt := [EM_2_31_0, EM_2_31_1]

theorem CM_2_31_ok : covM (Nat.blt 31 survO.length) (survM.getD 2 default).1 (survB.getD 31 default).1 (survM.getD 2 default).2.2
      (survB.getD 31 default).2.2 CM_2_31 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 31 default).2.2 CM_2_31 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_31, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_2_31_0
  · exact VM_2_31_1

end P20.E138
