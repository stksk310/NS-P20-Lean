module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_11_45_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_45_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 45 default).2.2
    EM_11_45_0.1 true (samePerms.contains EM_11_45_0.1) EM_11_45_0.2.1 EM_11_45_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_45_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_45_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 45 default).2.2
    EM_11_45_1.1 true (samePerms.contains EM_11_45_1.1) EM_11_45_1.2.1 EM_11_45_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_45 : List PEnt := [EM_11_45_0, EM_11_45_1]

theorem CM_11_45_ok : covM (Nat.blt 45 survO.length) (survM.getD 11 default).1 (survB.getD 45 default).1 (survM.getD 11 default).2.2
      (survB.getD 45 default).2.2 CM_11_45 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 45 default).2.2 CM_11_45 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_45, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_11_45_0
  · exact VM_11_45_1

def EM_11_46_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_46_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 46 default).2.2
    EM_11_46_0.1 true (samePerms.contains EM_11_46_0.1) EM_11_46_0.2.1 EM_11_46_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_46_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_46_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 46 default).2.2
    EM_11_46_1.1 true (samePerms.contains EM_11_46_1.1) EM_11_46_1.2.1 EM_11_46_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_46 : List PEnt := [EM_11_46_0, EM_11_46_1]

theorem CM_11_46_ok : covM (Nat.blt 46 survO.length) (survM.getD 11 default).1 (survB.getD 46 default).1 (survM.getD 11 default).2.2
      (survB.getD 46 default).2.2 CM_11_46 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 46 default).2.2 CM_11_46 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_46, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_11_46_0
  · exact VM_11_46_1

def EM_11_47_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_47_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 47 default).2.2
    EM_11_47_0.1 true (samePerms.contains EM_11_47_0.1) EM_11_47_0.2.1 EM_11_47_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_47_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_47_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 47 default).2.2
    EM_11_47_1.1 true (samePerms.contains EM_11_47_1.1) EM_11_47_1.2.1 EM_11_47_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_47 : List PEnt := [EM_11_47_0, EM_11_47_1]

theorem CM_11_47_ok : covM (Nat.blt 47 survO.length) (survM.getD 11 default).1 (survB.getD 47 default).1 (survM.getD 11 default).2.2
      (survB.getD 47 default).2.2 CM_11_47 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 47 default).2.2 CM_11_47 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_47, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_11_47_0
  · exact VM_11_47_1

def EM_11_48_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_48_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 48 default).2.2
    EM_11_48_0.1 true (samePerms.contains EM_11_48_0.1) EM_11_48_0.2.1 EM_11_48_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_48_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_48_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 48 default).2.2
    EM_11_48_1.1 true (samePerms.contains EM_11_48_1.1) EM_11_48_1.2.1 EM_11_48_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_48 : List PEnt := [EM_11_48_0, EM_11_48_1]

theorem CM_11_48_ok : covM (Nat.blt 48 survO.length) (survM.getD 11 default).1 (survB.getD 48 default).1 (survM.getD 11 default).2.2
      (survB.getD 48 default).2.2 CM_11_48 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 48 default).2.2 CM_11_48 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_48, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_11_48_0
  · exact VM_11_48_1

def EM_11_49_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_49_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 49 default).2.2
    EM_11_49_0.1 true (samePerms.contains EM_11_49_0.1) EM_11_49_0.2.1 EM_11_49_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_49_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_49_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 49 default).2.2
    EM_11_49_1.1 true (samePerms.contains EM_11_49_1.1) EM_11_49_1.2.1 EM_11_49_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_49 : List PEnt := [EM_11_49_0, EM_11_49_1]

theorem CM_11_49_ok : covM (Nat.blt 49 survO.length) (survM.getD 11 default).1 (survB.getD 49 default).1 (survM.getD 11 default).2.2
      (survB.getD 49 default).2.2 CM_11_49 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 49 default).2.2 CM_11_49 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_49, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_11_49_0
  · exact VM_11_49_1

def EM_11_50_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_50_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 50 default).2.2
    EM_11_50_0.1 true (samePerms.contains EM_11_50_0.1) EM_11_50_0.2.1 EM_11_50_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_50_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_50_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 50 default).2.2
    EM_11_50_1.1 true (samePerms.contains EM_11_50_1.1) EM_11_50_1.2.1 EM_11_50_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_50 : List PEnt := [EM_11_50_0, EM_11_50_1]

theorem CM_11_50_ok : covM (Nat.blt 50 survO.length) (survM.getD 11 default).1 (survB.getD 50 default).1 (survM.getD 11 default).2.2
      (survB.getD 50 default).2.2 CM_11_50 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 50 default).2.2 CM_11_50 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_50, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_11_50_0
  · exact VM_11_50_1

end P20.E138
