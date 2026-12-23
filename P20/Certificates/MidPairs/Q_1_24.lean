module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_1_59_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 10 [0, 1] (some (3, 1, 3)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 14 [0, 1] (some (2, 4, 0)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 14 [0, 1] (some (0, 3, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 14]]⟩⟩])
theorem VM_1_59_0 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 59 default).2.2
    EM_1_59_0.1 true (samePerms.contains EM_1_59_0.1) EM_1_59_0.2.1 EM_1_59_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_1_59_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 10 [0, 1] (some (3, 4, 3)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 7 [0, 2] (some (0, 3, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 16 [0, 2] (some (0, 3, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 23], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 5 [0, 3] (some (3, 0, 3)) 0 0 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 10], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 5 [0, 3] (some (3, 4, 3)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 10], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [4]]⟩⟩])
theorem VM_1_59_1 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 59 default).2.2
    EM_1_59_1.1 true (samePerms.contains EM_1_59_1.1) EM_1_59_1.2.1 EM_1_59_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_1_59 : List PEnt := [EM_1_59_0, EM_1_59_1]

theorem CM_1_59_ok : covM (Nat.blt 59 survO.length) (survM.getD 1 default).1 (survB.getD 59 default).1 (survM.getD 1 default).2.2
      (survB.getD 59 default).2.2 CM_1_59 = true ∧
    ValidM (survM.getD 1 default).2.2 (survB.getD 59 default).2.2 CM_1_59 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_1_59, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_1_59_0
  · exact VM_1_59_1

def EM_1_60_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [14, 12]])
theorem VM_1_60_0 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 60 default).2.2
    EM_1_60_0.1 true (samePerms.contains EM_1_60_0.1) EM_1_60_0.2.1 EM_1_60_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_1_60_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [14, 12]])
theorem VM_1_60_1 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 60 default).2.2
    EM_1_60_1.1 true (samePerms.contains EM_1_60_1.1) EM_1_60_1.2.1 EM_1_60_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_1_60 : List PEnt := [EM_1_60_0, EM_1_60_1]

theorem CM_1_60_ok : covM (Nat.blt 60 survO.length) (survM.getD 1 default).1 (survB.getD 60 default).1 (survM.getD 1 default).2.2
      (survB.getD 60 default).2.2 CM_1_60 = true ∧
    ValidM (survM.getD 1 default).2.2 (survB.getD 60 default).2.2 CM_1_60 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_1_60, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_1_60_0
  · exact VM_1_60_1

def EM_1_61_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [18, 16]])
theorem VM_1_61_0 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 61 default).2.2
    EM_1_61_0.1 true (samePerms.contains EM_1_61_0.1) EM_1_61_0.2.1 EM_1_61_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_1_61_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [18, 16]])
theorem VM_1_61_1 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 61 default).2.2
    EM_1_61_1.1 true (samePerms.contains EM_1_61_1.1) EM_1_61_1.2.1 EM_1_61_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_1_61 : List PEnt := [EM_1_61_0, EM_1_61_1]

theorem CM_1_61_ok : covM (Nat.blt 61 survO.length) (survM.getD 1 default).1 (survB.getD 61 default).1 (survM.getD 1 default).2.2
      (survB.getD 61 default).2.2 CM_1_61 = true ∧
    ValidM (survM.getD 1 default).2.2 (survB.getD 61 default).2.2 CM_1_61 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_1_61, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_1_61_0
  · exact VM_1_61_1

def EM_1_62_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 10 [0, 1] (some (3, 1, 3)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 13 [0, 1] (some (2, 4, 0)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 19], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 13 [0, 1] (some (0, 1, 3)) 1 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 14]]⟩⟩ [⟨(some 0), 2, 63, [[]]⟩],
    .signedEnd 5 [0, 2] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_1_62_0 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 62 default).2.2
    EM_1_62_0.1 true (samePerms.contains EM_1_62_0.1) EM_1_62_0.2.1 EM_1_62_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_1_62_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 4, 2)) 3 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 7 [0, 1] (some (3, 4, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 10 [0, 1] (some (3, 4, 3)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 15 [0, 1] (some (3, 1, 2)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 16]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 5 [0, 2] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [8]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_1_62_1 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 62 default).2.2
    EM_1_62_1.1 true (samePerms.contains EM_1_62_1.1) EM_1_62_1.2.1 EM_1_62_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_1_62 : List PEnt := [EM_1_62_0, EM_1_62_1]

theorem CM_1_62_ok : covM (Nat.blt 62 survO.length) (survM.getD 1 default).1 (survB.getD 62 default).1 (survM.getD 1 default).2.2
      (survB.getD 62 default).2.2 CM_1_62 = true ∧
    ValidM (survM.getD 1 default).2.2 (survB.getD 62 default).2.2 CM_1_62 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_1_62, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_1_62_0
  · exact VM_1_62_1

def EM_1_63_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [14, 12]])
theorem VM_1_63_0 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 63 default).2.2
    EM_1_63_0.1 true (samePerms.contains EM_1_63_0.1) EM_1_63_0.2.1 EM_1_63_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_1_63_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [14, 12]])
theorem VM_1_63_1 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 63 default).2.2
    EM_1_63_1.1 true (samePerms.contains EM_1_63_1.1) EM_1_63_1.2.1 EM_1_63_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_1_63 : List PEnt := [EM_1_63_0, EM_1_63_1]

theorem CM_1_63_ok : covM (Nat.blt 63 survO.length) (survM.getD 1 default).1 (survB.getD 63 default).1 (survM.getD 1 default).2.2
      (survB.getD 63 default).2.2 CM_1_63 = true ∧
    ValidM (survM.getD 1 default).2.2 (survB.getD 63 default).2.2 CM_1_63 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_1_63, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_1_63_0
  · exact VM_1_63_1

def EM_1_64_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [18, 16]])
theorem VM_1_64_0 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 64 default).2.2
    EM_1_64_0.1 true (samePerms.contains EM_1_64_0.1) EM_1_64_0.2.1 EM_1_64_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_1_64_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [18, 16]])
theorem VM_1_64_1 : checkPairCase (survM.getD 1 default).2.2 (survB.getD 64 default).2.2
    EM_1_64_1.1 true (samePerms.contains EM_1_64_1.1) EM_1_64_1.2.1 EM_1_64_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_1_64 : List PEnt := [EM_1_64_0, EM_1_64_1]

theorem CM_1_64_ok : covM (Nat.blt 64 survO.length) (survM.getD 1 default).1 (survB.getD 64 default).1 (survM.getD 1 default).2.2
      (survB.getD 64 default).2.2 CM_1_64 = true ∧
    ValidM (survM.getD 1 default).2.2 (survB.getD 64 default).2.2 CM_1_64 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_1_64, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_1_64_0
  · exact VM_1_64_1

end P20.E138
