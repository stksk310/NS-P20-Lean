module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_9_23_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_23_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 23 default).2.2
    EM_9_23_0.1 true (samePerms.contains EM_9_23_0.1) EM_9_23_0.2.1 EM_9_23_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_23_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_23_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 23 default).2.2
    EM_9_23_1.1 true (samePerms.contains EM_9_23_1.1) EM_9_23_1.2.1 EM_9_23_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_23_2 : PEnt := ([3, 2, 0, 4, 1], none,
  [.signedAdd 10 [0, 1] (some (4, 2, 3)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 12 [0, 1] (some (0, 3, 3)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 14 [0, 1] (some (0, 1, 3)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 20 [0, 1] (some (0, 2, 2)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 20], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 10 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩])
theorem VM_9_23_2 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 23 default).2.2
    EM_9_23_2.1 true (samePerms.contains EM_9_23_2.1) EM_9_23_2.2.1 EM_9_23_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_23 : List PEnt := [EM_9_23_0, EM_9_23_1, EM_9_23_2]

theorem CM_9_23_ok : covM (Nat.blt 23 survO.length) (survM.getD 9 default).1 (survB.getD 23 default).1 (survM.getD 9 default).2.2
      (survB.getD 23 default).2.2 CM_9_23 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 23 default).2.2 CM_9_23 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_23, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_9_23_0
  · exact VM_9_23_1
  · exact VM_9_23_2

def EM_9_24_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [14, 12]])
theorem VM_9_24_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 24 default).2.2
    EM_9_24_0.1 true (samePerms.contains EM_9_24_0.1) EM_9_24_0.2.1 EM_9_24_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_24_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [14, 12]])
theorem VM_9_24_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 24 default).2.2
    EM_9_24_1.1 true (samePerms.contains EM_9_24_1.1) EM_9_24_1.2.1 EM_9_24_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_24_2 : PEnt := ([2, 3, 0, 4, 1], none,
  [.cycle 1 1 [14, 12]])
theorem VM_9_24_2 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 24 default).2.2
    EM_9_24_2.1 true (samePerms.contains EM_9_24_2.1) EM_9_24_2.2.1 EM_9_24_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_24 : List PEnt := [EM_9_24_0, EM_9_24_1, EM_9_24_2]

theorem CM_9_24_ok : covM (Nat.blt 24 survO.length) (survM.getD 9 default).1 (survB.getD 24 default).1 (survM.getD 9 default).2.2
      (survB.getD 24 default).2.2 CM_9_24 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 24 default).2.2 CM_9_24 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_24, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_9_24_0
  · exact VM_9_24_1
  · exact VM_9_24_2

def EM_9_25_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [18, 16]])
theorem VM_9_25_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 25 default).2.2
    EM_9_25_0.1 true (samePerms.contains EM_9_25_0.1) EM_9_25_0.2.1 EM_9_25_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_25_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [18, 16]])
theorem VM_9_25_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 25 default).2.2
    EM_9_25_1.1 true (samePerms.contains EM_9_25_1.1) EM_9_25_1.2.1 EM_9_25_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_25_2 : PEnt := ([2, 3, 0, 4, 1], none,
  [.cycle 1 1 [18, 16]])
theorem VM_9_25_2 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 25 default).2.2
    EM_9_25_2.1 true (samePerms.contains EM_9_25_2.1) EM_9_25_2.2.1 EM_9_25_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_25 : List PEnt := [EM_9_25_0, EM_9_25_1, EM_9_25_2]

theorem CM_9_25_ok : covM (Nat.blt 25 survO.length) (survM.getD 9 default).1 (survB.getD 25 default).1 (survM.getD 9 default).2.2
      (survB.getD 25 default).2.2 CM_9_25 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 25 default).2.2 CM_9_25 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_25, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_9_25_0
  · exact VM_9_25_1
  · exact VM_9_25_2

def EM_9_26_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 13 [0, 1] (some (4, 3, 0)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 4 [0, 3] (some (3, 1, 0)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 5 [0, 3] (some (3, 0, 2)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩])
theorem VM_9_26_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 26 default).2.2
    EM_9_26_0.1 true (samePerms.contains EM_9_26_0.1) EM_9_26_0.2.1 EM_9_26_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_26_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_26_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 26 default).2.2
    EM_9_26_1.1 true (samePerms.contains EM_9_26_1.1) EM_9_26_1.2.1 EM_9_26_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_26_2 : PEnt := ([2, 3, 0, 4, 1], none,
  [.signedAdd 10 [0, 1] (some (4, 3, 3)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 12 [0, 1] (some (0, 2, 3)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 14 [0, 1] (some (0, 2, 3)) 3 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 15 [0, 1] (some (4, 2, 2)) 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 10 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩])
theorem VM_9_26_2 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 26 default).2.2
    EM_9_26_2.1 true (samePerms.contains EM_9_26_2.1) EM_9_26_2.2.1 EM_9_26_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_26 : List PEnt := [EM_9_26_0, EM_9_26_1, EM_9_26_2]

theorem CM_9_26_ok : covM (Nat.blt 26 survO.length) (survM.getD 9 default).1 (survB.getD 26 default).1 (survM.getD 9 default).2.2
      (survB.getD 26 default).2.2 CM_9_26 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 26 default).2.2 CM_9_26 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_26, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_9_26_0
  · exact VM_9_26_1
  · exact VM_9_26_2

end P20.E138
