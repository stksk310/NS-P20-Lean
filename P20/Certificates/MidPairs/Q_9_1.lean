module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_9_3_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 14 [0, 1] (some (4, 3, 0)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 19 [0, 1] (some (0, 1, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 20 [0, 1] (some (0, 2, 2)) 2 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 17], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 4 [0, 3] (some (3, 1, 0)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 5 [0, 3] (some (3, 0, 2)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩])
theorem VM_9_3_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 3 default).2.2
    EM_9_3_0.1 true (samePerms.contains EM_9_3_0.1) EM_9_3_0.2.1 EM_9_3_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_3_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 5 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_3_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 3 default).2.2
    EM_9_3_1.1 true (samePerms.contains EM_9_3_1.1) EM_9_3_1.2.1 EM_9_3_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_3_2 : PEnt := ([2, 3, 0, 4, 1], none,
  [.signedAdd 10 [0, 1] (some (4, 3, 3)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 12 [0, 1] (some (0, 2, 3)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 15 [0, 1] (some (0, 2, 3)) 3 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 16 [0, 1] (some (4, 2, 2)) 4 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 10 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩])
theorem VM_9_3_2 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 3 default).2.2
    EM_9_3_2.1 true (samePerms.contains EM_9_3_2.1) EM_9_3_2.2.1 EM_9_3_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_3 : List PEnt := [EM_9_3_0, EM_9_3_1, EM_9_3_2]

theorem CM_9_3_ok : covM (Nat.blt 3 survO.length) (survM.getD 9 default).1 (survB.getD 3 default).1 (survM.getD 9 default).2.2
      (survB.getD 3 default).2.2 CM_9_3 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 3 default).2.2 CM_9_3 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_3, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_9_3_0
  · exact VM_9_3_1
  · exact VM_9_3_2

def EM_9_4_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [14, 12]])
theorem VM_9_4_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 4 default).2.2
    EM_9_4_0.1 true (samePerms.contains EM_9_4_0.1) EM_9_4_0.2.1 EM_9_4_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_4_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [14, 12]])
theorem VM_9_4_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 4 default).2.2
    EM_9_4_1.1 true (samePerms.contains EM_9_4_1.1) EM_9_4_1.2.1 EM_9_4_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_4_2 : PEnt := ([2, 3, 0, 4, 1], none,
  [.cycle 1 1 [14, 12]])
theorem VM_9_4_2 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 4 default).2.2
    EM_9_4_2.1 true (samePerms.contains EM_9_4_2.1) EM_9_4_2.2.1 EM_9_4_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_4 : List PEnt := [EM_9_4_0, EM_9_4_1, EM_9_4_2]

theorem CM_9_4_ok : covM (Nat.blt 4 survO.length) (survM.getD 9 default).1 (survB.getD 4 default).1 (survM.getD 9 default).2.2
      (survB.getD 4 default).2.2 CM_9_4 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 4 default).2.2 CM_9_4 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_4, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_9_4_0
  · exact VM_9_4_1
  · exact VM_9_4_2

def EM_9_5_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [18, 16]])
theorem VM_9_5_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 5 default).2.2
    EM_9_5_0.1 true (samePerms.contains EM_9_5_0.1) EM_9_5_0.2.1 EM_9_5_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_5_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [22, 20]])
theorem VM_9_5_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 5 default).2.2
    EM_9_5_1.1 true (samePerms.contains EM_9_5_1.1) EM_9_5_1.2.1 EM_9_5_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_5_2 : PEnt := ([2, 3, 0, 4, 1], none,
  [.cycle 1 1 [18, 16]])
theorem VM_9_5_2 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 5 default).2.2
    EM_9_5_2.1 true (samePerms.contains EM_9_5_2.1) EM_9_5_2.2.1 EM_9_5_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_5 : List PEnt := [EM_9_5_0, EM_9_5_1, EM_9_5_2]

theorem CM_9_5_ok : covM (Nat.blt 5 survO.length) (survM.getD 9 default).1 (survB.getD 5 default).1 (survM.getD 9 default).2.2
      (survB.getD 5 default).2.2 CM_9_5 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 5 default).2.2 CM_9_5 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_5, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_9_5_0
  · exact VM_9_5_1
  · exact VM_9_5_2

def EM_9_6_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 14 [0, 1] (some (4, 3, 0)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 19 [0, 1] (some (0, 1, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 20 [0, 1] (some (0, 2, 2)) 2 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 17], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 4 [0, 3] (some (3, 1, 0)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 5 [0, 3] (some (3, 0, 2)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩])
theorem VM_9_6_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 6 default).2.2
    EM_9_6_0.1 true (samePerms.contains EM_9_6_0.1) EM_9_6_0.2.1 EM_9_6_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_6_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 5 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_6_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 6 default).2.2
    EM_9_6_1.1 true (samePerms.contains EM_9_6_1.1) EM_9_6_1.2.1 EM_9_6_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_6_2 : PEnt := ([2, 3, 0, 4, 1], none,
  [.signedAdd 10 [0, 1] (some (4, 3, 3)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 12 [0, 1] (some (0, 2, 3)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 15 [0, 1] (some (0, 2, 3)) 3 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 16 [0, 1] (some (4, 2, 2)) 4 10 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 10 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩])
theorem VM_9_6_2 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 6 default).2.2
    EM_9_6_2.1 true (samePerms.contains EM_9_6_2.1) EM_9_6_2.2.1 EM_9_6_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_6 : List PEnt := [EM_9_6_0, EM_9_6_1, EM_9_6_2]

theorem CM_9_6_ok : covM (Nat.blt 6 survO.length) (survM.getD 9 default).1 (survB.getD 6 default).1 (survM.getD 9 default).2.2
      (survB.getD 6 default).2.2 CM_9_6 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 6 default).2.2 CM_9_6 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_6, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_9_6_0
  · exact VM_9_6_1
  · exact VM_9_6_2

end P20.E138
