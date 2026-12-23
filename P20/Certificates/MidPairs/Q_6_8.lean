module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_6_16_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 4 [0, 1] (some (0, 3, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_6_16_0 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 16 default).2.2
    EM_6_16_0.1 true (samePerms.contains EM_6_16_0.1) EM_6_16_0.2.1 EM_6_16_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_16_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_16_1 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 16 default).2.2
    EM_6_16_1.1 true (samePerms.contains EM_6_16_1.1) EM_6_16_1.2.1 EM_6_16_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_16_2 : PEnt := ([4, 2, 0, 1, 3], none,
  [.signedAdd 17 [0, 1] none 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 17 [0, 1] (some (2, 3, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 14 [0, 2] (some (0, 4, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_6_16_2 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 16 default).2.2
    EM_6_16_2.1 true (samePerms.contains EM_6_16_2.1) EM_6_16_2.2.1 EM_6_16_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_6_16 : List PEnt := [EM_6_16_0, EM_6_16_1, EM_6_16_2]

theorem CM_6_16_ok : covM (Nat.blt 16 survO.length) (survM.getD 6 default).1 (survB.getD 16 default).1 (survM.getD 6 default).2.2
      (survB.getD 16 default).2.2 CM_6_16 = true ∧
    ValidM (survM.getD 6 default).2.2 (survB.getD 16 default).2.2 CM_6_16 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_6_16, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_6_16_0
  · exact VM_6_16_1
  · exact VM_6_16_2

def EM_6_17_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 4 [0, 1] (some (0, 3, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_6_17_0 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 17 default).2.2
    EM_6_17_0.1 true (samePerms.contains EM_6_17_0.1) EM_6_17_0.2.1 EM_6_17_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_17_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_17_1 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 17 default).2.2
    EM_6_17_1.1 true (samePerms.contains EM_6_17_1.1) EM_6_17_1.2.1 EM_6_17_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_17_2 : PEnt := ([4, 2, 0, 1, 3], none,
  [.signedAdd 17 [0, 1] none 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 17 [0, 1] (some (2, 3, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 14 [0, 2] (some (0, 4, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_6_17_2 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 17 default).2.2
    EM_6_17_2.1 true (samePerms.contains EM_6_17_2.1) EM_6_17_2.2.1 EM_6_17_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_6_17 : List PEnt := [EM_6_17_0, EM_6_17_1, EM_6_17_2]

theorem CM_6_17_ok : covM (Nat.blt 17 survO.length) (survM.getD 6 default).1 (survB.getD 17 default).1 (survM.getD 6 default).2.2
      (survB.getD 17 default).2.2 CM_6_17 = true ∧
    ValidM (survM.getD 6 default).2.2 (survB.getD 17 default).2.2 CM_6_17 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_6_17, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_6_17_0
  · exact VM_6_17_1
  · exact VM_6_17_2

def EM_6_18_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [17, 15]])
theorem VM_6_18_0 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 18 default).2.2
    EM_6_18_0.1 true (samePerms.contains EM_6_18_0.1) EM_6_18_0.2.1 EM_6_18_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_18_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_18_1 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 18 default).2.2
    EM_6_18_1.1 true (samePerms.contains EM_6_18_1.1) EM_6_18_1.2.1 EM_6_18_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_18_2 : PEnt := ([4, 2, 0, 1, 3], none,
  [.signedAdd 17 [0, 1] none 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 17 [0, 1] (some (2, 3, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 14 [0, 2] (some (0, 4, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_6_18_2 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 18 default).2.2
    EM_6_18_2.1 true (samePerms.contains EM_6_18_2.1) EM_6_18_2.2.1 EM_6_18_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_6_18 : List PEnt := [EM_6_18_0, EM_6_18_1, EM_6_18_2]

theorem CM_6_18_ok : covM (Nat.blt 18 survO.length) (survM.getD 6 default).1 (survB.getD 18 default).1 (survM.getD 6 default).2.2
      (survB.getD 18 default).2.2 CM_6_18 = true ∧
    ValidM (survM.getD 6 default).2.2 (survB.getD 18 default).2.2 CM_6_18 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_6_18, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_6_18_0
  · exact VM_6_18_1
  · exact VM_6_18_2

end P20.E138
