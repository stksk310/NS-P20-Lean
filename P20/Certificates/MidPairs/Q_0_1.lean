module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_0_1_0 : PEnt := ([2, 0, 4, 3, 1], none,
  [.cycle 1 1 [20, 18]])
theorem VM_0_1_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 1 default).2.2
    EM_0_1_0.1 true (samePerms.contains EM_0_1_0.1) EM_0_1_0.2.1 EM_0_1_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_1_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_1_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 1 default).2.2
    EM_0_1_1.1 true (samePerms.contains EM_0_1_1.1) EM_0_1_1.2.1 EM_0_1_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_1_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_1_2 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 1 default).2.2
    EM_0_1_2.1 true (samePerms.contains EM_0_1_2.1) EM_0_1_2.2.1 EM_0_1_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_1_3 : PEnt := ([2, 3, 0, 4, 1], none,
  [.cycle 1 1 [18, 16]])
theorem VM_0_1_3 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 1 default).2.2
    EM_0_1_3.1 true (samePerms.contains EM_0_1_3.1) EM_0_1_3.2.1 EM_0_1_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_1_4 : PEnt := ([3, 0, 4, 1, 2], none,
  [.cycle 1 1 [22, 20]])
theorem VM_0_1_4 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 1 default).2.2
    EM_0_1_4.1 true (samePerms.contains EM_0_1_4.1) EM_0_1_4.2.1 EM_0_1_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_1_5 : PEnt := ([3, 0, 4, 2, 1], none,
  [.cycle 1 1 [20, 18]])
theorem VM_0_1_5 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 1 default).2.2
    EM_0_1_5.1 true (samePerms.contains EM_0_1_5.1) EM_0_1_5.2.1 EM_0_1_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_1 : List PEnt := [EM_0_1_0, EM_0_1_1, EM_0_1_2, EM_0_1_3, EM_0_1_4, EM_0_1_5]

theorem CM_0_1_ok : covM (Nat.blt 1 survO.length) (survM.getD 0 default).1 (survB.getD 1 default).1 (survM.getD 0 default).2.2
      (survB.getD 1 default).2.2 CM_0_1 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 1 default).2.2 CM_0_1 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_0_1_0
  · exact VM_0_1_1
  · exact VM_0_1_2
  · exact VM_0_1_3
  · exact VM_0_1_4
  · exact VM_0_1_5

def EM_0_2_0 : PEnt := ([2, 0, 4, 3, 1], none,
  [.cycle 1 1 [24, 22]])
theorem VM_0_2_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 2 default).2.2
    EM_0_2_0.1 true (samePerms.contains EM_0_2_0.1) EM_0_2_0.2.1 EM_0_2_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_2_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_2_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 2 default).2.2
    EM_0_2_1.1 true (samePerms.contains EM_0_2_1.1) EM_0_2_1.2.1 EM_0_2_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_2_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_2_2 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 2 default).2.2
    EM_0_2_2.1 true (samePerms.contains EM_0_2_2.1) EM_0_2_2.2.1 EM_0_2_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_2_3 : PEnt := ([2, 3, 0, 4, 1], none,
  [.cycle 1 1 [22, 20]])
theorem VM_0_2_3 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 2 default).2.2
    EM_0_2_3.1 true (samePerms.contains EM_0_2_3.1) EM_0_2_3.2.1 EM_0_2_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_2_4 : PEnt := ([3, 0, 4, 1, 2], none,
  [.cycle 1 1 [26, 24]])
theorem VM_0_2_4 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 2 default).2.2
    EM_0_2_4.1 true (samePerms.contains EM_0_2_4.1) EM_0_2_4.2.1 EM_0_2_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_2_5 : PEnt := ([3, 0, 4, 2, 1], none,
  [.cycle 1 1 [24, 22]])
theorem VM_0_2_5 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 2 default).2.2
    EM_0_2_5.1 true (samePerms.contains EM_0_2_5.1) EM_0_2_5.2.1 EM_0_2_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_2 : List PEnt := [EM_0_2_0, EM_0_2_1, EM_0_2_2, EM_0_2_3, EM_0_2_4, EM_0_2_5]

theorem CM_0_2_ok : covM (Nat.blt 2 survO.length) (survM.getD 0 default).1 (survB.getD 2 default).1 (survM.getD 0 default).2.2
      (survB.getD 2 default).2.2 CM_0_2 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 2 default).2.2 CM_0_2 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_2, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_0_2_0
  · exact VM_0_2_1
  · exact VM_0_2_2
  · exact VM_0_2_3
  · exact VM_0_2_4
  · exact VM_0_2_5

end P20.E138
