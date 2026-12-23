module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_5_28_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 6 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 11 [0, 1] (some (0, 2, 0)) 3 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 4 [0, 3] (some (3, 1, 0)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 6 [0, 3] (some (3, 0, 2)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_28_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 28 default).2.2
    EM_5_28_0.1 true (samePerms.contains EM_5_28_0.1) EM_5_28_0.2.1 EM_5_28_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_28_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 6 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_28_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 28 default).2.2
    EM_5_28_1.1 true (samePerms.contains EM_5_28_1.1) EM_5_28_1.2.1 EM_5_28_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_28_2 : PEnt := ([2, 3, 0, 4, 1], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 11 [0, 1] (some (0, 2, 0)) 3 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 1] (some (4, 3, 3)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 16 [0, 1] (some (0, 2, 3)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 17 [0, 1] (some (4, 2, 2)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 12 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_5_28_2 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 28 default).2.2
    EM_5_28_2.1 true (samePerms.contains EM_5_28_2.1) EM_5_28_2.2.1 EM_5_28_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_28 : List PEnt := [EM_5_28_0, EM_5_28_1, EM_5_28_2]

theorem CM_5_28_ok : covM (Nat.blt 28 survO.length) (survM.getD 5 default).1 (survB.getD 28 default).1 (survM.getD 5 default).2.2
      (survB.getD 28 default).2.2 CM_5_28 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 28 default).2.2 CM_5_28 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_28, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_5_28_0
  · exact VM_5_28_1
  · exact VM_5_28_2

def EM_5_29_0 : PEnt := ([1, 3, 2, 0, 4], none,
  [.cycle 0 1 [6, 4]])
theorem VM_5_29_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 29 default).2.2
    EM_5_29_0.1 true (samePerms.contains EM_5_29_0.1) EM_5_29_0.2.1 EM_5_29_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_29_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [16, 14]])
theorem VM_5_29_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 29 default).2.2
    EM_5_29_1.1 true (samePerms.contains EM_5_29_1.1) EM_5_29_1.2.1 EM_5_29_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_29_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 4, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_29_2 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 29 default).2.2
    EM_5_29_2.1 true (samePerms.contains EM_5_29_2.1) EM_5_29_2.2.1 EM_5_29_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_29_3 : PEnt := ([4, 0, 3, 2, 1], none,
  [.cycle 0 1 [6, 4]])
theorem VM_5_29_3 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 29 default).2.2
    EM_5_29_3.1 true (samePerms.contains EM_5_29_3.1) EM_5_29_3.2.1 EM_5_29_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_29 : List PEnt := [EM_5_29_0, EM_5_29_1, EM_5_29_2, EM_5_29_3]

theorem CM_5_29_ok : covM (Nat.blt 29 survO.length) (survM.getD 5 default).1 (survB.getD 29 default).1 (survM.getD 5 default).2.2
      (survB.getD 29 default).2.2 CM_5_29 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 29 default).2.2 CM_5_29 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_29, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact VM_5_29_0
  · exact VM_5_29_1
  · exact VM_5_29_2
  · exact VM_5_29_3

def EM_5_30_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_30_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 30 default).2.2
    EM_5_30_0.1 true (samePerms.contains EM_5_30_0.1) EM_5_30_0.2.1 EM_5_30_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_30_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 4, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_30_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 30 default).2.2
    EM_5_30_1.1 true (samePerms.contains EM_5_30_1.1) EM_5_30_1.2.1 EM_5_30_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_30_2 : PEnt := ([4, 0, 3, 2, 1], none,
  [.cycle 0 1 [6, 4]])
theorem VM_5_30_2 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 30 default).2.2
    EM_5_30_2.1 true (samePerms.contains EM_5_30_2.1) EM_5_30_2.2.1 EM_5_30_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_30 : List PEnt := [EM_5_30_0, EM_5_30_1, EM_5_30_2]

theorem CM_5_30_ok : covM (Nat.blt 30 survO.length) (survM.getD 5 default).1 (survB.getD 30 default).1 (survM.getD 5 default).2.2
      (survB.getD 30 default).2.2 CM_5_30 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 30 default).2.2 CM_5_30 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_30, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_5_30_0
  · exact VM_5_30_1
  · exact VM_5_30_2

end P20.E138
