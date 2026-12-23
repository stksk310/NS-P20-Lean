module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_9_32_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_32_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 32 default).2.2
    EM_9_32_0.1 true (samePerms.contains EM_9_32_0.1) EM_9_32_0.2.1 EM_9_32_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_32_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_32_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 32 default).2.2
    EM_9_32_1.1 true (samePerms.contains EM_9_32_1.1) EM_9_32_1.2.1 EM_9_32_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_32_2 : PEnt := ([3, 2, 0, 4, 1], none,
  [.signedAdd 10 [0, 1] (some (4, 2, 3)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 13 [0, 1] (some (0, 1, 3)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 19 [0, 1] (some (0, 2, 2)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 18], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 10 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩])
theorem VM_9_32_2 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 32 default).2.2
    EM_9_32_2.1 true (samePerms.contains EM_9_32_2.1) EM_9_32_2.2.1 EM_9_32_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_32 : List PEnt := [EM_9_32_0, EM_9_32_1, EM_9_32_2]

theorem CM_9_32_ok : covM (Nat.blt 32 survO.length) (survM.getD 9 default).1 (survB.getD 32 default).1 (survM.getD 9 default).2.2
      (survB.getD 32 default).2.2 CM_9_32 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 32 default).2.2 CM_9_32 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_32, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_9_32_0
  · exact VM_9_32_1
  · exact VM_9_32_2

def EM_9_33_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 4 [0, 1] (some (0, 4, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_33_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 33 default).2.2
    EM_9_33_0.1 true (samePerms.contains EM_9_33_0.1) EM_9_33_0.2.1 EM_9_33_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_33_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 4 [0, 1] (some (0, 3, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_33_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 33 default).2.2
    EM_9_33_1.1 true (samePerms.contains EM_9_33_1.1) EM_9_33_1.2.1 EM_9_33_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_33 : List PEnt := [EM_9_33_0, EM_9_33_1]

theorem CM_9_33_ok : covM (Nat.blt 33 survO.length) (survM.getD 9 default).1 (survB.getD 33 default).1 (survM.getD 9 default).2.2
      (survB.getD 33 default).2.2 CM_9_33 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 33 default).2.2 CM_9_33 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_33, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_9_33_0
  · exact VM_9_33_1

def EM_9_34_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_34_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 34 default).2.2
    EM_9_34_0.1 true (samePerms.contains EM_9_34_0.1) EM_9_34_0.2.1 EM_9_34_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_34_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_34_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 34 default).2.2
    EM_9_34_1.1 true (samePerms.contains EM_9_34_1.1) EM_9_34_1.2.1 EM_9_34_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_34 : List PEnt := [EM_9_34_0, EM_9_34_1]

theorem CM_9_34_ok : covM (Nat.blt 34 survO.length) (survM.getD 9 default).1 (survB.getD 34 default).1 (survM.getD 9 default).2.2
      (survB.getD 34 default).2.2 CM_9_34 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 34 default).2.2 CM_9_34 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_34, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_9_34_0
  · exact VM_9_34_1

def EM_9_35_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [18, 16]])
theorem VM_9_35_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 35 default).2.2
    EM_9_35_0.1 true (samePerms.contains EM_9_35_0.1) EM_9_35_0.2.1 EM_9_35_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_35_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_35_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 35 default).2.2
    EM_9_35_1.1 true (samePerms.contains EM_9_35_1.1) EM_9_35_1.2.1 EM_9_35_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_35 : List PEnt := [EM_9_35_0, EM_9_35_1]

theorem CM_9_35_ok : covM (Nat.blt 35 survO.length) (survM.getD 9 default).1 (survB.getD 35 default).1 (survM.getD 9 default).2.2
      (survB.getD 35 default).2.2 CM_9_35 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 35 default).2.2 CM_9_35 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_35, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_9_35_0
  · exact VM_9_35_1

def EM_9_36_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_36_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 36 default).2.2
    EM_9_36_0.1 true (samePerms.contains EM_9_36_0.1) EM_9_36_0.2.1 EM_9_36_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_36_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_36_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 36 default).2.2
    EM_9_36_1.1 true (samePerms.contains EM_9_36_1.1) EM_9_36_1.2.1 EM_9_36_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_36 : List PEnt := [EM_9_36_0, EM_9_36_1]

theorem CM_9_36_ok : covM (Nat.blt 36 survO.length) (survM.getD 9 default).1 (survB.getD 36 default).1 (survM.getD 9 default).2.2
      (survB.getD 36 default).2.2 CM_9_36 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 36 default).2.2 CM_9_36 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_36, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_9_36_0
  · exact VM_9_36_1

end P20.E138
