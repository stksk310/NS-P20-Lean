module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_0_24_0 : PEnt := ([2, 0, 4, 3, 1], none,
  [.cycle 1 1 [20, 18]])
theorem VM_0_24_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 24 default).2.2
    EM_0_24_0.1 true (samePerms.contains EM_0_24_0.1) EM_0_24_0.2.1 EM_0_24_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_24_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_24_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 24 default).2.2
    EM_0_24_1.1 true (samePerms.contains EM_0_24_1.1) EM_0_24_1.2.1 EM_0_24_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_24_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_24_2 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 24 default).2.2
    EM_0_24_2.1 true (samePerms.contains EM_0_24_2.1) EM_0_24_2.2.1 EM_0_24_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_24_3 : PEnt := ([2, 3, 0, 4, 1], none,
  [.cycle 1 1 [18, 16]])
theorem VM_0_24_3 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 24 default).2.2
    EM_0_24_3.1 true (samePerms.contains EM_0_24_3.1) EM_0_24_3.2.1 EM_0_24_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_24_4 : PEnt := ([3, 0, 4, 1, 2], none,
  [.cycle 1 1 [20, 18]])
theorem VM_0_24_4 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 24 default).2.2
    EM_0_24_4.1 true (samePerms.contains EM_0_24_4.1) EM_0_24_4.2.1 EM_0_24_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_24_5 : PEnt := ([3, 0, 4, 2, 1], none,
  [.cycle 1 1 [20, 18]])
theorem VM_0_24_5 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 24 default).2.2
    EM_0_24_5.1 true (samePerms.contains EM_0_24_5.1) EM_0_24_5.2.1 EM_0_24_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_24 : List PEnt := [EM_0_24_0, EM_0_24_1, EM_0_24_2, EM_0_24_3, EM_0_24_4, EM_0_24_5]

theorem CM_0_24_ok : covM (Nat.blt 24 survO.length) (survM.getD 0 default).1 (survB.getD 24 default).1 (survM.getD 0 default).2.2
      (survB.getD 24 default).2.2 CM_0_24 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 24 default).2.2 CM_0_24 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_24, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_0_24_0
  · exact VM_0_24_1
  · exact VM_0_24_2
  · exact VM_0_24_3
  · exact VM_0_24_4
  · exact VM_0_24_5

def EM_0_25_0 : PEnt := ([2, 0, 4, 3, 1], none,
  [.cycle 1 1 [24, 22]])
theorem VM_0_25_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 25 default).2.2
    EM_0_25_0.1 true (samePerms.contains EM_0_25_0.1) EM_0_25_0.2.1 EM_0_25_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_25_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_25_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 25 default).2.2
    EM_0_25_1.1 true (samePerms.contains EM_0_25_1.1) EM_0_25_1.2.1 EM_0_25_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_25_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_25_2 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 25 default).2.2
    EM_0_25_2.1 true (samePerms.contains EM_0_25_2.1) EM_0_25_2.2.1 EM_0_25_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_25_3 : PEnt := ([2, 3, 0, 4, 1], none,
  [.cycle 1 1 [22, 20]])
theorem VM_0_25_3 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 25 default).2.2
    EM_0_25_3.1 true (samePerms.contains EM_0_25_3.1) EM_0_25_3.2.1 EM_0_25_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_25_4 : PEnt := ([3, 0, 4, 1, 2], none,
  [.cycle 1 1 [24, 22]])
theorem VM_0_25_4 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 25 default).2.2
    EM_0_25_4.1 true (samePerms.contains EM_0_25_4.1) EM_0_25_4.2.1 EM_0_25_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_25_5 : PEnt := ([3, 0, 4, 2, 1], none,
  [.cycle 1 1 [24, 22]])
theorem VM_0_25_5 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 25 default).2.2
    EM_0_25_5.1 true (samePerms.contains EM_0_25_5.1) EM_0_25_5.2.1 EM_0_25_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_25 : List PEnt := [EM_0_25_0, EM_0_25_1, EM_0_25_2, EM_0_25_3, EM_0_25_4, EM_0_25_5]

theorem CM_0_25_ok : covM (Nat.blt 25 survO.length) (survM.getD 0 default).1 (survB.getD 25 default).1 (survM.getD 0 default).2.2
      (survB.getD 25 default).2.2 CM_0_25 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 25 default).2.2 CM_0_25 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_25, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_0_25_0
  · exact VM_0_25_1
  · exact VM_0_25_2
  · exact VM_0_25_3
  · exact VM_0_25_4
  · exact VM_0_25_5

end P20.E138
