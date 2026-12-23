module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_5_24_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [10, 8]])
theorem VM_5_24_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 24 default).2.2
    EM_5_24_0.1 true (samePerms.contains EM_5_24_0.1) EM_5_24_0.2.1 EM_5_24_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_24_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [10, 8]])
theorem VM_5_24_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 24 default).2.2
    EM_5_24_1.1 true (samePerms.contains EM_5_24_1.1) EM_5_24_1.2.1 EM_5_24_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_24_2 : PEnt := ([2, 3, 0, 4, 1], none,
  [.cycle 1 1 [14, 12]])
theorem VM_5_24_2 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 24 default).2.2
    EM_5_24_2.1 true (samePerms.contains EM_5_24_2.1) EM_5_24_2.2.1 EM_5_24_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_24 : List PEnt := [EM_5_24_0, EM_5_24_1, EM_5_24_2]

theorem CM_5_24_ok : covM (Nat.blt 24 survO.length) (survM.getD 5 default).1 (survB.getD 24 default).1 (survM.getD 5 default).2.2
      (survB.getD 24 default).2.2 CM_5_24 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 24 default).2.2 CM_5_24 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_24, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_5_24_0
  · exact VM_5_24_1
  · exact VM_5_24_2

def EM_5_25_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [14, 12]])
theorem VM_5_25_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 25 default).2.2
    EM_5_25_0.1 true (samePerms.contains EM_5_25_0.1) EM_5_25_0.2.1 EM_5_25_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_25_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [14, 12]])
theorem VM_5_25_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 25 default).2.2
    EM_5_25_1.1 true (samePerms.contains EM_5_25_1.1) EM_5_25_1.2.1 EM_5_25_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_25_2 : PEnt := ([2, 3, 0, 4, 1], none,
  [.cycle 1 1 [18, 16]])
theorem VM_5_25_2 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 25 default).2.2
    EM_5_25_2.1 true (samePerms.contains EM_5_25_2.1) EM_5_25_2.2.1 EM_5_25_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_25 : List PEnt := [EM_5_25_0, EM_5_25_1, EM_5_25_2]

theorem CM_5_25_ok : covM (Nat.blt 25 survO.length) (survM.getD 5 default).1 (survB.getD 25 default).1 (survM.getD 5 default).2.2
      (survB.getD 25 default).2.2 CM_5_25 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 25 default).2.2 CM_5_25 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_25, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_5_25_0
  · exact VM_5_25_1
  · exact VM_5_25_2

def EM_5_26_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 6 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 11 [0, 1] (some (0, 2, 0)) 3 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 4 [0, 3] (some (3, 1, 0)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 6 [0, 3] (some (3, 0, 2)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_26_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 26 default).2.2
    EM_5_26_0.1 true (samePerms.contains EM_5_26_0.1) EM_5_26_0.2.1 EM_5_26_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_26_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 4, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 6 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_26_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 26 default).2.2
    EM_5_26_1.1 true (samePerms.contains EM_5_26_1.1) EM_5_26_1.2.1 EM_5_26_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_26_2 : PEnt := ([2, 3, 0, 4, 1], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 11 [0, 1] (some (0, 2, 0)) 3 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 1] (some (4, 3, 3)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 16 [0, 1] (some (0, 2, 3)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 17 [0, 1] (some (4, 2, 2)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 12 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_5_26_2 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 26 default).2.2
    EM_5_26_2.1 true (samePerms.contains EM_5_26_2.1) EM_5_26_2.2.1 EM_5_26_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_26 : List PEnt := [EM_5_26_0, EM_5_26_1, EM_5_26_2]

theorem CM_5_26_ok : covM (Nat.blt 26 survO.length) (survM.getD 5 default).1 (survB.getD 26 default).1 (survM.getD 5 default).2.2
      (survB.getD 26 default).2.2 CM_5_26 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 26 default).2.2 CM_5_26 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_26, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_5_26_0
  · exact VM_5_26_1
  · exact VM_5_26_2

def EM_5_27_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 6 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 11 [0, 1] (some (0, 2, 0)) 3 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 4 [0, 3] (some (3, 1, 0)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 6 [0, 3] (some (3, 0, 2)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_27_0 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 27 default).2.2
    EM_5_27_0.1 true (samePerms.contains EM_5_27_0.1) EM_5_27_0.2.1 EM_5_27_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_27_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 4, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 6 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_5_27_1 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 27 default).2.2
    EM_5_27_1.1 true (samePerms.contains EM_5_27_1.1) EM_5_27_1.2.1 EM_5_27_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_5_27_2 : PEnt := ([2, 3, 0, 4, 1], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 11 [0, 1] (some (0, 2, 0)) 3 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 1] (some (4, 3, 3)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 16 [0, 1] (some (0, 2, 3)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 17 [0, 1] (some (4, 2, 2)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 12 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_5_27_2 : checkPairCase (survM.getD 5 default).2.2 (survB.getD 27 default).2.2
    EM_5_27_2.1 true (samePerms.contains EM_5_27_2.1) EM_5_27_2.2.1 EM_5_27_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_5_27 : List PEnt := [EM_5_27_0, EM_5_27_1, EM_5_27_2]

theorem CM_5_27_ok : covM (Nat.blt 27 survO.length) (survM.getD 5 default).1 (survB.getD 27 default).1 (survM.getD 5 default).2.2
      (survB.getD 27 default).2.2 CM_5_27 = true ∧
    ValidM (survM.getD 5 default).2.2 (survB.getD 27 default).2.2 CM_5_27 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_5_27, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_5_27_0
  · exact VM_5_27_1
  · exact VM_5_27_2

end P20.E138
