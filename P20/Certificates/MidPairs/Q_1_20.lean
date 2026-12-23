module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_1_35_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [18, 16]])
theorem VM_1_35_0 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 35 default).2.2
    EM_1_35_0.1 true (samePerms.contains EM_1_35_0.1) EM_1_35_0.2.1 EM_1_35_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_1_35_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 10 [0, 1] (some (3, 1, 3)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 13 [0, 1] (some (2, 4, 0)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 19], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 16 [0, 1] (some (0, 2, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 16]]⟩⟩])
theorem VM_1_35_1 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 35 default).2.2
    EM_1_35_1.1 true (samePerms.contains EM_1_35_1.1) EM_1_35_1.2.1 EM_1_35_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_1_35 : List PEnt := [EM_1_35_0, EM_1_35_1]

theorem CM_1_35_ok : covM (Nat.blt 35 survO.length) (survM.getD 1 default).1 (survB.getD 35 default).1 (survM.getD 1 default).2.2
      (survB.getD 35 default).2.2 CM_1_35 = true ∧
    ValidM (survM.getD 1 default).2.2 (survB.getD 35 default).2.2 CM_1_35 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_1_35, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_1_35_0
  · exact VM_1_35_1

def EM_1_36_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 10 [0, 1] (some (3, 4, 3)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 15 [0, 1] (some (3, 1, 2)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 16]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 7 [0, 2] (some (0, 3, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 16 [0, 2] (some (0, 3, 0)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 5 [0, 3] (some (3, 0, 3)) 0 0 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 10], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 5 [0, 3] (some (3, 4, 3)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 10], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩])
theorem VM_1_36_0 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 36 default).2.2
    EM_1_36_0.1 true (samePerms.contains EM_1_36_0.1) EM_1_36_0.2.1 EM_1_36_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_1_36_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 10 [0, 1] (some (3, 1, 3)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 13 [0, 1] (some (2, 4, 0)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 19], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 16 [0, 1] (some (0, 2, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 18]]⟩⟩])
theorem VM_1_36_1 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 36 default).2.2
    EM_1_36_1.1 true (samePerms.contains EM_1_36_1.1) EM_1_36_1.2.1 EM_1_36_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_1_36 : List PEnt := [EM_1_36_0, EM_1_36_1]

theorem CM_1_36_ok : covM (Nat.blt 36 survO.length) (survM.getD 1 default).1 (survB.getD 36 default).1 (survM.getD 1 default).2.2
      (survB.getD 36 default).2.2 CM_1_36 = true ∧
    ValidM (survM.getD 1 default).2.2 (survB.getD 36 default).2.2 CM_1_36 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_1_36, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_1_36_0
  · exact VM_1_36_1

def EM_1_37_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 10 [0, 1] (some (3, 4, 3)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 7 [0, 2] (some (0, 3, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 16 [0, 2] (some (0, 3, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 5 [0, 3] (some (3, 0, 3)) 0 0 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 10], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 5 [0, 3] (some (3, 4, 3)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 10], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩])
theorem VM_1_37_0 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 37 default).2.2
    EM_1_37_0.1 true (samePerms.contains EM_1_37_0.1) EM_1_37_0.2.1 EM_1_37_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_1_37_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 10 [0, 1] (some (3, 1, 3)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 14 [0, 1] (some (2, 4, 0)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 19], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 14 [0, 1] (some (0, 3, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 19], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 14]]⟩⟩])
theorem VM_1_37_1 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 37 default).2.2
    EM_1_37_1.1 true (samePerms.contains EM_1_37_1.1) EM_1_37_1.2.1 EM_1_37_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_1_37 : List PEnt := [EM_1_37_0, EM_1_37_1]

theorem CM_1_37_ok : covM (Nat.blt 37 survO.length) (survM.getD 1 default).1 (survB.getD 37 default).1 (survM.getD 1 default).2.2
      (survB.getD 37 default).2.2 CM_1_37 = true ∧
    ValidM (survM.getD 1 default).2.2 (survB.getD 37 default).2.2 CM_1_37 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_1_37, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_1_37_0
  · exact VM_1_37_1

def EM_1_38_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 10 [0, 1] (some (3, 4, 3)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 7 [0, 2] (some (0, 3, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 16 [0, 2] (some (0, 3, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 23], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 5 [0, 3] (some (3, 0, 3)) 0 0 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 10], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 5 [0, 3] (some (3, 4, 3)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 10], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩])
theorem VM_1_38_0 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 38 default).2.2
    EM_1_38_0.1 true (samePerms.contains EM_1_38_0.1) EM_1_38_0.2.1 EM_1_38_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_1_38_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 10 [0, 1] (some (3, 1, 3)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 14 [0, 1] (some (2, 4, 0)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 14 [0, 1] (some (0, 3, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 14]]⟩⟩])
theorem VM_1_38_1 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 38 default).2.2
    EM_1_38_1.1 true (samePerms.contains EM_1_38_1.1) EM_1_38_1.2.1 EM_1_38_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_1_38 : List PEnt := [EM_1_38_0, EM_1_38_1]

theorem CM_1_38_ok : covM (Nat.blt 38 survO.length) (survM.getD 1 default).1 (survB.getD 38 default).1 (survM.getD 1 default).2.2
      (survB.getD 38 default).2.2 CM_1_38 = true ∧
    ValidM (survM.getD 1 default).2.2 (survB.getD 38 default).2.2 CM_1_38 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_1_38, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_1_38_0
  · exact VM_1_38_1

def EM_1_39_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 10 [0, 1] (some (3, 4, 3)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 15 [0, 1] (some (3, 1, 2)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 14]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 5 [0, 2] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_1_39_0 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 39 default).2.2
    EM_1_39_0.1 true (samePerms.contains EM_1_39_0.1) EM_1_39_0.2.1 EM_1_39_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_1_39_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 10 [0, 1] (some (2, 0, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩])
theorem VM_1_39_1 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 39 default).2.2
    EM_1_39_1.1 true (samePerms.contains EM_1_39_1.1) EM_1_39_1.2.1 EM_1_39_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_1_39 : List PEnt := [EM_1_39_0, EM_1_39_1]

theorem CM_1_39_ok : covM (Nat.blt 39 survO.length) (survM.getD 1 default).1 (survB.getD 39 default).1 (survM.getD 1 default).2.2
      (survB.getD 39 default).2.2 CM_1_39 = true ∧
    ValidM (survM.getD 1 default).2.2 (survB.getD 39 default).2.2 CM_1_39 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_1_39, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_1_39_0
  · exact VM_1_39_1

def EM_1_40_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 1 1 [25, 23]])
theorem VM_1_40_0 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 40 default).2.2
    EM_1_40_0.1 true (samePerms.contains EM_1_40_0.1) EM_1_40_0.2.1 EM_1_40_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_1_40_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 1 1 [23, 21]])
theorem VM_1_40_1 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 40 default).2.2
    EM_1_40_1.1 true (samePerms.contains EM_1_40_1.1) EM_1_40_1.2.1 EM_1_40_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_1_40 : List PEnt := [EM_1_40_0, EM_1_40_1]

theorem CM_1_40_ok : covM (Nat.blt 40 survO.length) (survM.getD 1 default).1 (survB.getD 40 default).1 (survM.getD 1 default).2.2
      (survB.getD 40 default).2.2 CM_1_40 = true ∧
    ValidM (survM.getD 1 default).2.2 (survB.getD 40 default).2.2 CM_1_40 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_1_40, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_1_40_0
  · exact VM_1_40_1

end P20.E138
