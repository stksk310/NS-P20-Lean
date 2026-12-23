module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_11_24_0 : PEnt := ([0, 3, 2, 1, 4], none,
  [.cycle 1 1 [10, 8]])
theorem VM_11_24_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 24 default).2.2
    EM_11_24_0.1 true (samePerms.contains EM_11_24_0.1) EM_11_24_0.2.1 EM_11_24_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_24_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_24_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 24 default).2.2
    EM_11_24_1.1 true (samePerms.contains EM_11_24_1.1) EM_11_24_1.2.1 EM_11_24_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_24_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_24_2 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 24 default).2.2
    EM_11_24_2.1 true (samePerms.contains EM_11_24_2.1) EM_11_24_2.2.1 EM_11_24_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_24 : List PEnt := [EM_11_24_0, EM_11_24_1, EM_11_24_2]

theorem CM_11_24_ok : covM (Nat.blt 24 survO.length) (survM.getD 11 default).1 (survB.getD 24 default).1 (survM.getD 11 default).2.2
      (survB.getD 24 default).2.2 CM_11_24 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 24 default).2.2 CM_11_24 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_24, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_11_24_0
  · exact VM_11_24_1
  · exact VM_11_24_2

def EM_11_25_0 : PEnt := ([0, 3, 2, 1, 4], none,
  [.cycle 1 1 [16, 14]])
theorem VM_11_25_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 25 default).2.2
    EM_11_25_0.1 true (samePerms.contains EM_11_25_0.1) EM_11_25_0.2.1 EM_11_25_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_25_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_25_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 25 default).2.2
    EM_11_25_1.1 true (samePerms.contains EM_11_25_1.1) EM_11_25_1.2.1 EM_11_25_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_25_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_25_2 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 25 default).2.2
    EM_11_25_2.1 true (samePerms.contains EM_11_25_2.1) EM_11_25_2.2.1 EM_11_25_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_25 : List PEnt := [EM_11_25_0, EM_11_25_1, EM_11_25_2]

theorem CM_11_25_ok : covM (Nat.blt 25 survO.length) (survM.getD 11 default).1 (survB.getD 25 default).1 (survM.getD 11 default).2.2
      (survB.getD 25 default).2.2 CM_11_25 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 25 default).2.2 CM_11_25 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_25, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_11_25_0
  · exact VM_11_25_1
  · exact VM_11_25_2

def EM_11_26_0 : PEnt := ([0, 3, 2, 1, 4], none,
  [.signedAdd 15 [0, 1] (some (0, 3, 3)) 2 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 17 [0, 1] none 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 2] (some (3, 1, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 14 [0, 2] (some (0, 3, 3)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 19 [0, 2] (some (0, 2, 2)) 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 14 [0, 3] (some (0, 4, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 14]]⟩⟩])
theorem VM_11_26_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 26 default).2.2
    EM_11_26_0.1 true (samePerms.contains EM_11_26_0.1) EM_11_26_0.2.1 EM_11_26_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_26_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_26_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 26 default).2.2
    EM_11_26_1.1 true (samePerms.contains EM_11_26_1.1) EM_11_26_1.2.1 EM_11_26_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_26_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_26_2 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 26 default).2.2
    EM_11_26_2.1 true (samePerms.contains EM_11_26_2.1) EM_11_26_2.2.1 EM_11_26_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_26 : List PEnt := [EM_11_26_0, EM_11_26_1, EM_11_26_2]

theorem CM_11_26_ok : covM (Nat.blt 26 survO.length) (survM.getD 11 default).1 (survB.getD 26 default).1 (survM.getD 11 default).2.2
      (survB.getD 26 default).2.2 CM_11_26 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 26 default).2.2 CM_11_26 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_26, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_11_26_0
  · exact VM_11_26_1
  · exact VM_11_26_2

def EM_11_27_0 : PEnt := ([0, 3, 2, 1, 4], none,
  [.signedAdd 12 [0, 2] (some (3, 1, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 14 [0, 2] (some (0, 4, 3)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 19 [0, 2] (some (0, 2, 2)) 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 14 [0, 3] (some (0, 4, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 14]]⟩⟩])
theorem VM_11_27_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 27 default).2.2
    EM_11_27_0.1 true (samePerms.contains EM_11_27_0.1) EM_11_27_0.2.1 EM_11_27_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_27_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_27_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 27 default).2.2
    EM_11_27_1.1 true (samePerms.contains EM_11_27_1.1) EM_11_27_1.2.1 EM_11_27_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_27_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 2 1 [4, 2]])
theorem VM_11_27_2 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 27 default).2.2
    EM_11_27_2.1 true (samePerms.contains EM_11_27_2.1) EM_11_27_2.2.1 EM_11_27_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_27 : List PEnt := [EM_11_27_0, EM_11_27_1, EM_11_27_2]

theorem CM_11_27_ok : covM (Nat.blt 27 survO.length) (survM.getD 11 default).1 (survB.getD 27 default).1 (survM.getD 11 default).2.2
      (survB.getD 27 default).2.2 CM_11_27 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 27 default).2.2 CM_11_27 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_27, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_11_27_0
  · exact VM_11_27_1
  · exact VM_11_27_2

end P20.E138
