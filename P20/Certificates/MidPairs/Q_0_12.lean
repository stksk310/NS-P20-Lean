module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_0_18_0 : PEnt := ([0, 2, 4, 1, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_18_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 18 default).2.2
    EM_0_18_0.1 true (samePerms.contains EM_0_18_0.1) EM_0_18_0.2.1 EM_0_18_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_18_1 : PEnt := ([2, 0, 4, 1, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_18_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 18 default).2.2
    EM_0_18_1.1 true (samePerms.contains EM_0_18_1.1) EM_0_18_1.2.1 EM_0_18_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_18_2 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [17, 15]])
theorem VM_0_18_2 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 18 default).2.2
    EM_0_18_2.1 true (samePerms.contains EM_0_18_2.1) EM_0_18_2.2.1 EM_0_18_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_18_3 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_18_3 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 18 default).2.2
    EM_0_18_3.1 true (samePerms.contains EM_0_18_3.1) EM_0_18_3.2.1 EM_0_18_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_18_4 : PEnt := ([3, 2, 4, 1, 0], none,
  [.signedEnd 12 [0, 1] none ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_0_18_4 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 18 default).2.2
    EM_0_18_4.1 true (samePerms.contains EM_0_18_4.1) EM_0_18_4.2.1 EM_0_18_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_18_5 : PEnt := ([4, 2, 0, 1, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_18_5 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 18 default).2.2
    EM_0_18_5.1 true (samePerms.contains EM_0_18_5.1) EM_0_18_5.2.1 EM_0_18_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_18 : List PEnt := [EM_0_18_0, EM_0_18_1, EM_0_18_2, EM_0_18_3, EM_0_18_4, EM_0_18_5]

theorem CM_0_18_ok : covM (Nat.blt 18 survO.length) (survM.getD 0 default).1 (survB.getD 18 default).1 (survM.getD 0 default).2.2
      (survB.getD 18 default).2.2 CM_0_18 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 18 default).2.2 CM_0_18 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_18, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_0_18_0
  · exact VM_0_18_1
  · exact VM_0_18_2
  · exact VM_0_18_3
  · exact VM_0_18_4
  · exact VM_0_18_5

def EM_0_19_0 : PEnt := ([0, 3, 1, 4, 2], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_19_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 19 default).2.2
    EM_0_19_0.1 true (samePerms.contains EM_0_19_0.1) EM_0_19_0.2.1 EM_0_19_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_19_1 : PEnt := ([0, 3, 2, 4, 1], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_19_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 19 default).2.2
    EM_0_19_1.1 true (samePerms.contains EM_0_19_1.1) EM_0_19_1.2.1 EM_0_19_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_19_2 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 15 [0, 1] (some (2, 4, 0)) 4 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 19], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 8 [0, 2] (some (0, 3, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 17 [0, 2] (some (0, 3, 0)) 3 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 6 [0, 3] (some (3, 0, 3)) 0 0 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 10], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 6 [0, 3] (some (3, 1, 3)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 10], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_0_19_2 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 19 default).2.2
    EM_0_19_2.1 true (samePerms.contains EM_0_19_2.1) EM_0_19_2.2.1 EM_0_19_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_19_3 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 12 [0, 1] (some (2, 1, 3)) 2 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 17 [0, 1] (some (0, 2, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 14]]⟩⟩])
theorem VM_0_19_3 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 19 default).2.2
    EM_0_19_3.1 true (samePerms.contains EM_0_19_3.1) EM_0_19_3.2.1 EM_0_19_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_19_4 : PEnt := ([2, 3, 0, 4, 1], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_19_4 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 19 default).2.2
    EM_0_19_4.1 true (samePerms.contains EM_0_19_4.1) EM_0_19_4.2.1 EM_0_19_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_19_5 : PEnt := ([3, 2, 0, 1, 4], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_19_5 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 19 default).2.2
    EM_0_19_5.1 true (samePerms.contains EM_0_19_5.1) EM_0_19_5.2.1 EM_0_19_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_19 : List PEnt := [EM_0_19_0, EM_0_19_1, EM_0_19_2, EM_0_19_3, EM_0_19_4, EM_0_19_5]

theorem CM_0_19_ok : covM (Nat.blt 19 survO.length) (survM.getD 0 default).1 (survB.getD 19 default).1 (survM.getD 0 default).2.2
      (survB.getD 19 default).2.2 CM_0_19 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 19 default).2.2 CM_0_19 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_19, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_0_19_0
  · exact VM_0_19_1
  · exact VM_0_19_2
  · exact VM_0_19_3
  · exact VM_0_19_4
  · exact VM_0_19_5

end P20.E138
