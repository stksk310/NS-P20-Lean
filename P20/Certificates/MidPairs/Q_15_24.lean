module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_15_24_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [7, 5]])
theorem VM_15_24_0 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 24 default).2.2
    EM_15_24_0.1 true (samePerms.contains EM_15_24_0.1) EM_15_24_0.2.1 EM_15_24_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_15_24_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [7, 5]])
theorem VM_15_24_1 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 24 default).2.2
    EM_15_24_1.1 true (samePerms.contains EM_15_24_1.1) EM_15_24_1.2.1 EM_15_24_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_15_24_2 : PEnt := ([2, 3, 1, 4, 0], none,
  [.cycle 0 1 [14, 12]])
theorem VM_15_24_2 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 24 default).2.2
    EM_15_24_2.1 true (samePerms.contains EM_15_24_2.1) EM_15_24_2.2.1 EM_15_24_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_15_24_3 : PEnt := ([2, 4, 0, 3, 1], none,
  [.cycle 1 1 [14, 12]])
theorem VM_15_24_3 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 24 default).2.2
    EM_15_24_3.1 true (samePerms.contains EM_15_24_3.1) EM_15_24_3.2.1 EM_15_24_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_15_24_4 : PEnt := ([3, 4, 1, 0, 2], none,
  [.cycle 0 1 [14, 12]])
theorem VM_15_24_4 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 24 default).2.2
    EM_15_24_4.1 true (samePerms.contains EM_15_24_4.1) EM_15_24_4.2.1 EM_15_24_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_15_24_5 : PEnt := ([4, 3, 1, 2, 0], none,
  [.cycle 0 1 [14, 12]])
theorem VM_15_24_5 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 24 default).2.2
    EM_15_24_5.1 true (samePerms.contains EM_15_24_5.1) EM_15_24_5.2.1 EM_15_24_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_15_24_6 : PEnt := ([4, 3, 2, 0, 1], none,
  [.cycle 0 1 [14, 12]])
theorem VM_15_24_6 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 24 default).2.2
    EM_15_24_6.1 true (samePerms.contains EM_15_24_6.1) EM_15_24_6.2.1 EM_15_24_6.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_15_24 : List PEnt := [EM_15_24_0, EM_15_24_1, EM_15_24_2, EM_15_24_3, EM_15_24_4, EM_15_24_5, EM_15_24_6]

theorem CM_15_24_ok : covM (Nat.blt 24 survO.length) (survM.getD 15 default).1 (survB.getD 24 default).1 (survM.getD 15 default).2.2
      (survB.getD 24 default).2.2 CM_15_24 = true ∧
    ValidM (survM.getD 15 default).2.2 (survB.getD 24 default).2.2 CM_15_24 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_15_24, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_15_24_0
  · exact VM_15_24_1
  · exact VM_15_24_2
  · exact VM_15_24_3
  · exact VM_15_24_4
  · exact VM_15_24_5
  · exact VM_15_24_6

end P20.E138
