module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_2_23_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_23_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 23 default).2.2
    EM_2_23_0.1 true (samePerms.contains EM_2_23_0.1) EM_2_23_0.2.1 EM_2_23_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_23_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 2, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_23_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 23 default).2.2
    EM_2_23_1.1 true (samePerms.contains EM_2_23_1.1) EM_2_23_1.2.1 EM_2_23_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_23_2 : PEnt := ([4, 0, 2, 1, 3], none,
  [.signedAdd 11 [0, 1] none 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 11 [0, 1] (some (3, 2, 3)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 13 [0, 1] (some (0, 3, 3)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 11 [0, 2] (some (2, 3, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 14]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_23_2 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 23 default).2.2
    EM_2_23_2.1 true (samePerms.contains EM_2_23_2.1) EM_2_23_2.2.1 EM_2_23_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_23 : List PEnt := [EM_2_23_0, EM_2_23_1, EM_2_23_2]

theorem CM_2_23_ok : covM (Nat.blt 23 survO.length) (survM.getD 2 default).1 (survB.getD 23 default).1 (survM.getD 2 default).2.2
      (survB.getD 23 default).2.2 CM_2_23 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 23 default).2.2 CM_2_23 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_23, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_2_23_0
  · exact VM_2_23_1
  · exact VM_2_23_2

def EM_2_24_0 : PEnt := ([0, 4, 2, 1, 3], none,
  [.cycle 1 1 [14, 12]])
theorem VM_2_24_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 24 default).2.2
    EM_2_24_0.1 true (samePerms.contains EM_2_24_0.1) EM_2_24_0.2.1 EM_2_24_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_24_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [14, 12]])
theorem VM_2_24_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 24 default).2.2
    EM_2_24_1.1 true (samePerms.contains EM_2_24_1.1) EM_2_24_1.2.1 EM_2_24_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_24_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [14, 12]])
theorem VM_2_24_2 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 24 default).2.2
    EM_2_24_2.1 true (samePerms.contains EM_2_24_2.1) EM_2_24_2.2.1 EM_2_24_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_24 : List PEnt := [EM_2_24_0, EM_2_24_1, EM_2_24_2]

theorem CM_2_24_ok : covM (Nat.blt 24 survO.length) (survM.getD 2 default).1 (survB.getD 24 default).1 (survM.getD 2 default).2.2
      (survB.getD 24 default).2.2 CM_2_24 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 24 default).2.2 CM_2_24 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_24, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_2_24_0
  · exact VM_2_24_1
  · exact VM_2_24_2

def EM_2_25_0 : PEnt := ([0, 4, 2, 1, 3], none,
  [.cycle 1 1 [20, 18]])
theorem VM_2_25_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 25 default).2.2
    EM_2_25_0.1 true (samePerms.contains EM_2_25_0.1) EM_2_25_0.2.1 EM_2_25_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_25_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [18, 16]])
theorem VM_2_25_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 25 default).2.2
    EM_2_25_1.1 true (samePerms.contains EM_2_25_1.1) EM_2_25_1.2.1 EM_2_25_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_25_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [18, 16]])
theorem VM_2_25_2 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 25 default).2.2
    EM_2_25_2.1 true (samePerms.contains EM_2_25_2.1) EM_2_25_2.2.1 EM_2_25_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_25 : List PEnt := [EM_2_25_0, EM_2_25_1, EM_2_25_2]

theorem CM_2_25_ok : covM (Nat.blt 25 survO.length) (survM.getD 2 default).1 (survB.getD 25 default).1 (survM.getD 2 default).2.2
      (survB.getD 25 default).2.2 CM_2_25 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 25 default).2.2 CM_2_25 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_25, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_2_25_0
  · exact VM_2_25_1
  · exact VM_2_25_2

def EM_2_26_0 : PEnt := ([0, 4, 2, 1, 3], none,
  [.signedAdd 12 [0, 1] (some (0, 3, 3)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 14 [0, 1] (some (0, 3, 3)) 2 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 15 [0, 1] none 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 17 [0, 1] (some (0, 2, 2)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 18], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 12 [0, 2] (some (0, 3, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 14]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_26_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 26 default).2.2
    EM_2_26_0.1 true (samePerms.contains EM_2_26_0.1) EM_2_26_0.2.1 EM_2_26_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_26_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 2, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 5 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 13 [0, 1] (some (4, 3, 0)) 4 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 5 [0, 3] (some (3, 0, 3)) 0 0 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 5 [0, 3] (some (3, 4, 3)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_2_26_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 26 default).2.2
    EM_2_26_1.1 true (samePerms.contains EM_2_26_1.1) EM_2_26_1.2.1 EM_2_26_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_26_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 5 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_26_2 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 26 default).2.2
    EM_2_26_2.1 true (samePerms.contains EM_2_26_2.1) EM_2_26_2.2.1 EM_2_26_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_26 : List PEnt := [EM_2_26_0, EM_2_26_1, EM_2_26_2]

theorem CM_2_26_ok : covM (Nat.blt 26 survO.length) (survM.getD 2 default).1 (survB.getD 26 default).1 (survM.getD 2 default).2.2
      (survB.getD 26 default).2.2 CM_2_26 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 26 default).2.2 CM_2_26 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_26, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_2_26_0
  · exact VM_2_26_1
  · exact VM_2_26_2

end P20.E138
