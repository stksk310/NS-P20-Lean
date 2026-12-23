module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_11_12_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_12_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 12 default).2.2
    EM_11_12_0.1 true (samePerms.contains EM_11_12_0.1) EM_11_12_0.2.1 EM_11_12_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_12_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_12_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 12 default).2.2
    EM_11_12_1.1 true (samePerms.contains EM_11_12_1.1) EM_11_12_1.2.1 EM_11_12_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_12 : List PEnt := [EM_11_12_0, EM_11_12_1]

theorem CM_11_12_ok : covM (Nat.blt 12 survO.length) (survM.getD 11 default).1 (survB.getD 12 default).1 (survM.getD 11 default).2.2
      (survB.getD 12 default).2.2 CM_11_12 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 12 default).2.2 CM_11_12 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_12, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_11_12_0
  · exact VM_11_12_1

def EM_11_13_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_13_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 13 default).2.2
    EM_11_13_0.1 true (samePerms.contains EM_11_13_0.1) EM_11_13_0.2.1 EM_11_13_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_13_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_13_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 13 default).2.2
    EM_11_13_1.1 true (samePerms.contains EM_11_13_1.1) EM_11_13_1.2.1 EM_11_13_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_13 : List PEnt := [EM_11_13_0, EM_11_13_1]

theorem CM_11_13_ok : covM (Nat.blt 13 survO.length) (survM.getD 11 default).1 (survB.getD 13 default).1 (survM.getD 11 default).2.2
      (survB.getD 13 default).2.2 CM_11_13 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 13 default).2.2 CM_11_13 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_13, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_11_13_0
  · exact VM_11_13_1

def EM_11_14_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_14_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 14 default).2.2
    EM_11_14_0.1 true (samePerms.contains EM_11_14_0.1) EM_11_14_0.2.1 EM_11_14_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_14_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_14_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 14 default).2.2
    EM_11_14_1.1 true (samePerms.contains EM_11_14_1.1) EM_11_14_1.2.1 EM_11_14_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_14 : List PEnt := [EM_11_14_0, EM_11_14_1]

theorem CM_11_14_ok : covM (Nat.blt 14 survO.length) (survM.getD 11 default).1 (survB.getD 14 default).1 (survM.getD 11 default).2.2
      (survB.getD 14 default).2.2 CM_11_14 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 14 default).2.2 CM_11_14 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_14, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_11_14_0
  · exact VM_11_14_1

def EM_11_15_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_15_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 15 default).2.2
    EM_11_15_0.1 true (samePerms.contains EM_11_15_0.1) EM_11_15_0.2.1 EM_11_15_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_15_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_15_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 15 default).2.2
    EM_11_15_1.1 true (samePerms.contains EM_11_15_1.1) EM_11_15_1.2.1 EM_11_15_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_15 : List PEnt := [EM_11_15_0, EM_11_15_1]

theorem CM_11_15_ok : covM (Nat.blt 15 survO.length) (survM.getD 11 default).1 (survB.getD 15 default).1 (survM.getD 11 default).2.2
      (survB.getD 15 default).2.2 CM_11_15 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 15 default).2.2 CM_11_15 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_15, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_11_15_0
  · exact VM_11_15_1

def EM_11_16_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_16_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 16 default).2.2
    EM_11_16_0.1 true (samePerms.contains EM_11_16_0.1) EM_11_16_0.2.1 EM_11_16_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_16_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_16_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 16 default).2.2
    EM_11_16_1.1 true (samePerms.contains EM_11_16_1.1) EM_11_16_1.2.1 EM_11_16_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_16 : List PEnt := [EM_11_16_0, EM_11_16_1]

theorem CM_11_16_ok : covM (Nat.blt 16 survO.length) (survM.getD 11 default).1 (survB.getD 16 default).1 (survM.getD 11 default).2.2
      (survB.getD 16 default).2.2 CM_11_16 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 16 default).2.2 CM_11_16 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_16, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_11_16_0
  · exact VM_11_16_1

def EM_11_17_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_17_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 17 default).2.2
    EM_11_17_0.1 true (samePerms.contains EM_11_17_0.1) EM_11_17_0.2.1 EM_11_17_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_17_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_17_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 17 default).2.2
    EM_11_17_1.1 true (samePerms.contains EM_11_17_1.1) EM_11_17_1.2.1 EM_11_17_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_17 : List PEnt := [EM_11_17_0, EM_11_17_1]

theorem CM_11_17_ok : covM (Nat.blt 17 survO.length) (survM.getD 11 default).1 (survB.getD 17 default).1 (survM.getD 11 default).2.2
      (survB.getD 17 default).2.2 CM_11_17 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 17 default).2.2 CM_11_17 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_17, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_11_17_0
  · exact VM_11_17_1

end P20.E138
