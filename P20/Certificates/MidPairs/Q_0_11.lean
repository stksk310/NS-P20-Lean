module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_0_16_0 : PEnt := ([0, 2, 4, 1, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_16_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 16 default).2.2
    EM_0_16_0.1 true (samePerms.contains EM_0_16_0.1) EM_0_16_0.2.1 EM_0_16_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_16_1 : PEnt := ([2, 0, 4, 1, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_16_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 16 default).2.2
    EM_0_16_1.1 true (samePerms.contains EM_0_16_1.1) EM_0_16_1.2.1 EM_0_16_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_16_2 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 12 [0, 1] (some (2, 0, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_0_16_2 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 16 default).2.2
    EM_0_16_2.1 true (samePerms.contains EM_0_16_2.1) EM_0_16_2.2.1 EM_0_16_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_16_3 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_16_3 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 16 default).2.2
    EM_0_16_3.1 true (samePerms.contains EM_0_16_3.1) EM_0_16_3.2.1 EM_0_16_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_16_4 : PEnt := ([3, 2, 4, 1, 0], none,
  [.signedEnd 12 [0, 1] none ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_0_16_4 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 16 default).2.2
    EM_0_16_4.1 true (samePerms.contains EM_0_16_4.1) EM_0_16_4.2.1 EM_0_16_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_16_5 : PEnt := ([4, 2, 0, 1, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_16_5 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 16 default).2.2
    EM_0_16_5.1 true (samePerms.contains EM_0_16_5.1) EM_0_16_5.2.1 EM_0_16_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_16 : List PEnt := [EM_0_16_0, EM_0_16_1, EM_0_16_2, EM_0_16_3, EM_0_16_4, EM_0_16_5]

theorem CM_0_16_ok : covM (Nat.blt 16 survO.length) (survM.getD 0 default).1 (survB.getD 16 default).1 (survM.getD 0 default).2.2
      (survB.getD 16 default).2.2 CM_0_16 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 16 default).2.2 CM_0_16 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_16, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_0_16_0
  · exact VM_0_16_1
  · exact VM_0_16_2
  · exact VM_0_16_3
  · exact VM_0_16_4
  · exact VM_0_16_5

def EM_0_17_0 : PEnt := ([0, 2, 4, 1, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_17_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 17 default).2.2
    EM_0_17_0.1 true (samePerms.contains EM_0_17_0.1) EM_0_17_0.2.1 EM_0_17_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_17_1 : PEnt := ([2, 0, 4, 1, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_17_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 17 default).2.2
    EM_0_17_1.1 true (samePerms.contains EM_0_17_1.1) EM_0_17_1.2.1 EM_0_17_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_17_2 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 12 [0, 1] (some (2, 0, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_0_17_2 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 17 default).2.2
    EM_0_17_2.1 true (samePerms.contains EM_0_17_2.1) EM_0_17_2.2.1 EM_0_17_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_17_3 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_17_3 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 17 default).2.2
    EM_0_17_3.1 true (samePerms.contains EM_0_17_3.1) EM_0_17_3.2.1 EM_0_17_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_17_4 : PEnt := ([3, 2, 4, 1, 0], none,
  [.signedEnd 12 [0, 1] none ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_0_17_4 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 17 default).2.2
    EM_0_17_4.1 true (samePerms.contains EM_0_17_4.1) EM_0_17_4.2.1 EM_0_17_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_17_5 : PEnt := ([4, 2, 0, 1, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_17_5 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 17 default).2.2
    EM_0_17_5.1 true (samePerms.contains EM_0_17_5.1) EM_0_17_5.2.1 EM_0_17_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_17 : List PEnt := [EM_0_17_0, EM_0_17_1, EM_0_17_2, EM_0_17_3, EM_0_17_4, EM_0_17_5]

theorem CM_0_17_ok : covM (Nat.blt 17 survO.length) (survM.getD 0 default).1 (survB.getD 17 default).1 (survM.getD 0 default).2.2
      (survB.getD 17 default).2.2 CM_0_17 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 17 default).2.2 CM_0_17 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_17, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_0_17_0
  · exact VM_0_17_1
  · exact VM_0_17_2
  · exact VM_0_17_3
  · exact VM_0_17_4
  · exact VM_0_17_5

end P20.E138
