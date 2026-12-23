module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_11_57_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_57_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 57 default).2.2
    EM_11_57_0.1 true (samePerms.contains EM_11_57_0.1) EM_11_57_0.2.1 EM_11_57_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_57_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_57_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 57 default).2.2
    EM_11_57_1.1 true (samePerms.contains EM_11_57_1.1) EM_11_57_1.2.1 EM_11_57_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_57 : List PEnt := [EM_11_57_0, EM_11_57_1]

theorem CM_11_57_ok : covM (Nat.blt 57 survO.length) (survM.getD 11 default).1 (survB.getD 57 default).1 (survM.getD 11 default).2.2
      (survB.getD 57 default).2.2 CM_11_57 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 57 default).2.2 CM_11_57 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_57, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_11_57_0
  · exact VM_11_57_1

def EM_11_58_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_58_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 58 default).2.2
    EM_11_58_0.1 true (samePerms.contains EM_11_58_0.1) EM_11_58_0.2.1 EM_11_58_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_58_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_58_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 58 default).2.2
    EM_11_58_1.1 true (samePerms.contains EM_11_58_1.1) EM_11_58_1.2.1 EM_11_58_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_58 : List PEnt := [EM_11_58_0, EM_11_58_1]

theorem CM_11_58_ok : covM (Nat.blt 58 survO.length) (survM.getD 11 default).1 (survB.getD 58 default).1 (survM.getD 11 default).2.2
      (survB.getD 58 default).2.2 CM_11_58 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 58 default).2.2 CM_11_58 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_58, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_11_58_0
  · exact VM_11_58_1

def EM_11_59_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_59_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 59 default).2.2
    EM_11_59_0.1 true (samePerms.contains EM_11_59_0.1) EM_11_59_0.2.1 EM_11_59_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_59_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_59_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 59 default).2.2
    EM_11_59_1.1 true (samePerms.contains EM_11_59_1.1) EM_11_59_1.2.1 EM_11_59_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_59 : List PEnt := [EM_11_59_0, EM_11_59_1]

theorem CM_11_59_ok : covM (Nat.blt 59 survO.length) (survM.getD 11 default).1 (survB.getD 59 default).1 (survM.getD 11 default).2.2
      (survB.getD 59 default).2.2 CM_11_59 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 59 default).2.2 CM_11_59 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_59, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_11_59_0
  · exact VM_11_59_1

def EM_11_60_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_60_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 60 default).2.2
    EM_11_60_0.1 true (samePerms.contains EM_11_60_0.1) EM_11_60_0.2.1 EM_11_60_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_60_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_60_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 60 default).2.2
    EM_11_60_1.1 true (samePerms.contains EM_11_60_1.1) EM_11_60_1.2.1 EM_11_60_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_60 : List PEnt := [EM_11_60_0, EM_11_60_1]

theorem CM_11_60_ok : covM (Nat.blt 60 survO.length) (survM.getD 11 default).1 (survB.getD 60 default).1 (survM.getD 11 default).2.2
      (survB.getD 60 default).2.2 CM_11_60 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 60 default).2.2 CM_11_60 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_60, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_11_60_0
  · exact VM_11_60_1

def EM_11_61_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_61_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 61 default).2.2
    EM_11_61_0.1 true (samePerms.contains EM_11_61_0.1) EM_11_61_0.2.1 EM_11_61_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_61_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_61_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 61 default).2.2
    EM_11_61_1.1 true (samePerms.contains EM_11_61_1.1) EM_11_61_1.2.1 EM_11_61_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_61 : List PEnt := [EM_11_61_0, EM_11_61_1]

theorem CM_11_61_ok : covM (Nat.blt 61 survO.length) (survM.getD 11 default).1 (survB.getD 61 default).1 (survM.getD 11 default).2.2
      (survB.getD 61 default).2.2 CM_11_61 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 61 default).2.2 CM_11_61 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_61, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_11_61_0
  · exact VM_11_61_1

def EM_11_62_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_62_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 62 default).2.2
    EM_11_62_0.1 true (samePerms.contains EM_11_62_0.1) EM_11_62_0.2.1 EM_11_62_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_62_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_62_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 62 default).2.2
    EM_11_62_1.1 true (samePerms.contains EM_11_62_1.1) EM_11_62_1.2.1 EM_11_62_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_62 : List PEnt := [EM_11_62_0, EM_11_62_1]

theorem CM_11_62_ok : covM (Nat.blt 62 survO.length) (survM.getD 11 default).1 (survB.getD 62 default).1 (survM.getD 11 default).2.2
      (survB.getD 62 default).2.2 CM_11_62 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 62 default).2.2 CM_11_62 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_62, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_11_62_0
  · exact VM_11_62_1

end P20.E138
