module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_5_3_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 11 [0, 1] (some (0, 2, 0)) 3 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 21 [0, 1] (some (0, 1, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 22 [0, 1] (some (0, 2, 2)) 2 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 17], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 4 [0, 3] (some (3, 1, 0)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 6 [0, 3] (some (3, 0, 2)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_3_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 3 default).2.2
    EM_5_3_0.1 true (samePerms.contains EM_5_3_0.1) EM_5_3_0.2.1 EM_5_3_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_3_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_3_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 3 default).2.2
    EM_5_3_1.1 true (samePerms.contains EM_5_3_1.1) EM_5_3_1.2.1 EM_5_3_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_3_2 : PEnt := ([2, 3, 0, 4, 1], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 11 [0, 1] (some (0, 2, 0)) 3 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 1] (some (4, 3, 3)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 17 [0, 1] (some (0, 2, 3)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 18 [0, 1] (some (4, 2, 2)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 12 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_5_3_2 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 3 default).2.2
    EM_5_3_2.1 true (samePerms.contains EM_5_3_2.1) EM_5_3_2.2.1 EM_5_3_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_3 : List PEnt := [EM_5_3_0, EM_5_3_1, EM_5_3_2]

theorem CM_5_3_ok : covM (Nat.blt 3 survO.length) (survM.getD 5 default).1 (survB.getD 3 default).1 (survM.getD 5 default).2.2
      (survB.getD 3 default).2.2 CM_5_3 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 3 default).2.2 CM_5_3 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_3, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_5_3_0
  · exact VM_5_3_1
  · exact VM_5_3_2

def EM_5_4_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [10, 8]])
theorem VM_5_4_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 4 default).2.2
    EM_5_4_0.1 true (samePerms.contains EM_5_4_0.1) EM_5_4_0.2.1 EM_5_4_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_4_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [10, 8]])
theorem VM_5_4_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 4 default).2.2
    EM_5_4_1.1 true (samePerms.contains EM_5_4_1.1) EM_5_4_1.2.1 EM_5_4_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_4_2 : PEnt := ([2, 3, 0, 4, 1], none,
  [.cycle 1 1 [14, 12]])
theorem VM_5_4_2 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 4 default).2.2
    EM_5_4_2.1 true (samePerms.contains EM_5_4_2.1) EM_5_4_2.2.1 EM_5_4_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_4 : List PEnt := [EM_5_4_0, EM_5_4_1, EM_5_4_2]

theorem CM_5_4_ok : covM (Nat.blt 4 survO.length) (survM.getD 5 default).1 (survB.getD 4 default).1 (survM.getD 5 default).2.2
      (survB.getD 4 default).2.2 CM_5_4 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 4 default).2.2 CM_5_4 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_4, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_5_4_0
  · exact VM_5_4_1
  · exact VM_5_4_2

def EM_5_5_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [14, 12]])
theorem VM_5_5_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 5 default).2.2
    EM_5_5_0.1 true (samePerms.contains EM_5_5_0.1) EM_5_5_0.2.1 EM_5_5_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_5_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [18, 16]])
theorem VM_5_5_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 5 default).2.2
    EM_5_5_1.1 true (samePerms.contains EM_5_5_1.1) EM_5_5_1.2.1 EM_5_5_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_5_2 : PEnt := ([2, 3, 0, 4, 1], none,
  [.cycle 1 1 [18, 16]])
theorem VM_5_5_2 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 5 default).2.2
    EM_5_5_2.1 true (samePerms.contains EM_5_5_2.1) EM_5_5_2.2.1 EM_5_5_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_5 : List PEnt := [EM_5_5_0, EM_5_5_1, EM_5_5_2]

theorem CM_5_5_ok : covM (Nat.blt 5 survO.length) (survM.getD 5 default).1 (survB.getD 5 default).1 (survM.getD 5 default).2.2
      (survB.getD 5 default).2.2 CM_5_5 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 5 default).2.2 CM_5_5 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_5, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_5_5_0
  · exact VM_5_5_1
  · exact VM_5_5_2

def EM_5_6_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 11 [0, 1] (some (0, 2, 0)) 3 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 21 [0, 1] (some (0, 1, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 22 [0, 1] (some (0, 2, 2)) 2 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 17], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 4 [0, 3] (some (3, 1, 0)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 6 [0, 3] (some (3, 0, 2)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_6_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 6 default).2.2
    EM_5_6_0.1 true (samePerms.contains EM_5_6_0.1) EM_5_6_0.2.1 EM_5_6_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_6_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_6_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 6 default).2.2
    EM_5_6_1.1 true (samePerms.contains EM_5_6_1.1) EM_5_6_1.2.1 EM_5_6_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_6_2 : PEnt := ([2, 3, 0, 4, 1], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 11 [0, 1] (some (0, 2, 0)) 3 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 1] (some (4, 3, 3)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 17 [0, 1] (some (0, 2, 3)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 18 [0, 1] (some (4, 2, 2)) 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 12 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_5_6_2 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 6 default).2.2
    EM_5_6_2.1 true (samePerms.contains EM_5_6_2.1) EM_5_6_2.2.1 EM_5_6_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_6 : List PEnt := [EM_5_6_0, EM_5_6_1, EM_5_6_2]

theorem CM_5_6_ok : covM (Nat.blt 6 survO.length) (survM.getD 5 default).1 (survB.getD 6 default).1 (survM.getD 5 default).2.2
      (survB.getD 6 default).2.2 CM_5_6 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 6 default).2.2 CM_5_6 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_6, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_5_6_0
  · exact VM_5_6_1
  · exact VM_5_6_2

end P20.E138
