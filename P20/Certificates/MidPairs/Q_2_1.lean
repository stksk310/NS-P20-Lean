module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_2_3_0 : PEnt := ([0, 4, 2, 1, 3], none,
  [.signedAdd 12 [0, 1] (some (0, 3, 3)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 16 [0, 1] none 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 18], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 18 [0, 1] (some (0, 2, 2)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 20], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 12 [0, 2] (some (0, 3, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 14]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_3_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 3 default).2.2
    EM_2_3_0.1 true (samePerms.contains EM_2_3_0.1) EM_2_3_0.2.1 EM_2_3_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_3_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 2, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 14 [0, 1] (some (4, 3, 0)) 4 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 19 [0, 1] (some (0, 1, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 20 [0, 1] (some (0, 2, 2)) 2 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 17], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 5 [0, 3] (some (3, 0, 3)) 0 0 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 5 [0, 3] (some (3, 4, 3)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_2_3_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 3 default).2.2
    EM_2_3_1.1 true (samePerms.contains EM_2_3_1.1) EM_2_3_1.2.1 EM_2_3_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_3_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_3_2 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 3 default).2.2
    EM_2_3_2.1 true (samePerms.contains EM_2_3_2.1) EM_2_3_2.2.1 EM_2_3_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_3 : List PEnt := [EM_2_3_0, EM_2_3_1, EM_2_3_2]

theorem CM_2_3_ok : covM (Nat.blt 3 survO.length) (survM.getD 2 default).1 (survB.getD 3 default).1 (survM.getD 2 default).2.2
      (survB.getD 3 default).2.2 CM_2_3 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 3 default).2.2 CM_2_3 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_3, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_2_3_0
  · exact VM_2_3_1
  · exact VM_2_3_2

def EM_2_4_0 : PEnt := ([0, 4, 2, 1, 3], none,
  [.cycle 1 1 [14, 12]])
theorem VM_2_4_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 4 default).2.2
    EM_2_4_0.1 true (samePerms.contains EM_2_4_0.1) EM_2_4_0.2.1 EM_2_4_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_4_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [14, 12]])
theorem VM_2_4_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 4 default).2.2
    EM_2_4_1.1 true (samePerms.contains EM_2_4_1.1) EM_2_4_1.2.1 EM_2_4_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_4_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [14, 12]])
theorem VM_2_4_2 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 4 default).2.2
    EM_2_4_2.1 true (samePerms.contains EM_2_4_2.1) EM_2_4_2.2.1 EM_2_4_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_4 : List PEnt := [EM_2_4_0, EM_2_4_1, EM_2_4_2]

theorem CM_2_4_ok : covM (Nat.blt 4 survO.length) (survM.getD 2 default).1 (survB.getD 4 default).1 (survM.getD 2 default).2.2
      (survB.getD 4 default).2.2 CM_2_4 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 4 default).2.2 CM_2_4 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_4, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_2_4_0
  · exact VM_2_4_1
  · exact VM_2_4_2

def EM_2_5_0 : PEnt := ([0, 4, 2, 1, 3], none,
  [.cycle 1 1 [24, 22]])
theorem VM_2_5_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 5 default).2.2
    EM_2_5_0.1 true (samePerms.contains EM_2_5_0.1) EM_2_5_0.2.1 EM_2_5_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_5_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [22, 20]])
theorem VM_2_5_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 5 default).2.2
    EM_2_5_1.1 true (samePerms.contains EM_2_5_1.1) EM_2_5_1.2.1 EM_2_5_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_5_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [18, 16]])
theorem VM_2_5_2 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 5 default).2.2
    EM_2_5_2.1 true (samePerms.contains EM_2_5_2.1) EM_2_5_2.2.1 EM_2_5_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_5 : List PEnt := [EM_2_5_0, EM_2_5_1, EM_2_5_2]

theorem CM_2_5_ok : covM (Nat.blt 5 survO.length) (survM.getD 2 default).1 (survB.getD 5 default).1 (survM.getD 2 default).2.2
      (survB.getD 5 default).2.2 CM_2_5 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 5 default).2.2 CM_2_5 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_5, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_2_5_0
  · exact VM_2_5_1
  · exact VM_2_5_2

def EM_2_6_0 : PEnt := ([0, 4, 2, 1, 3], none,
  [.signedAdd 12 [0, 1] (some (0, 3, 3)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 16 [0, 1] none 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 20], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 18 [0, 1] (some (0, 2, 2)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 22], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 12 [0, 2] (some (0, 3, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 14]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_6_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 6 default).2.2
    EM_2_6_0.1 true (samePerms.contains EM_2_6_0.1) EM_2_6_0.2.1 EM_2_6_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_6_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 2, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 14 [0, 1] (some (4, 3, 0)) 4 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 19 [0, 1] (some (0, 1, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 20 [0, 1] (some (0, 2, 2)) 2 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 17], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 5 [0, 3] (some (3, 0, 3)) 0 0 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 5 [0, 3] (some (3, 4, 3)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_2_6_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 6 default).2.2
    EM_2_6_1.1 true (samePerms.contains EM_2_6_1.1) EM_2_6_1.2.1 EM_2_6_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_6_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_6_2 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 6 default).2.2
    EM_2_6_2.1 true (samePerms.contains EM_2_6_2.1) EM_2_6_2.2.1 EM_2_6_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_6 : List PEnt := [EM_2_6_0, EM_2_6_1, EM_2_6_2]

theorem CM_2_6_ok : covM (Nat.blt 6 survO.length) (survM.getD 2 default).1 (survB.getD 6 default).1 (survM.getD 2 default).2.2
      (survB.getD 6 default).2.2 CM_2_6 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 6 default).2.2 CM_2_6 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_6, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_2_6_0
  · exact VM_2_6_1
  · exact VM_2_6_2

end P20.E138
