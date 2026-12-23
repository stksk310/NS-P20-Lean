module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_0_59_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 12 [0, 1] (some (3, 1, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 16 [0, 1] (some (2, 4, 0)) 4 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 16 [0, 1] (some (0, 3, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 10]]⟩⟩])
theorem VM_0_59_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 59 default).2.2
    EM_0_59_0.1 true (samePerms.contains EM_0_59_0.1) EM_0_59_0.2.1 EM_0_59_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_59_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 12 [0, 1] (some (3, 4, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 8 [0, 2] (some (0, 3, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 18 [0, 2] (some (0, 3, 0)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 23], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 6 [0, 3] (some (3, 0, 3)) 0 0 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 10], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 3 [0, 4] (some (4, 1, 0)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 3 [0, 4] (some (4, 2, 2)) 2 0 ⟨⟨[0, 1], [[8], [2]]⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 16 [0, 4] none 0 6 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 19], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [2]]⟩],
    .signedAdd 2 [0, 8] (some (0, 3, 0)) 3 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], [11]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 3 [0, 9] none 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], [13]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 4, 64, [[]]⟩],
    .signedAdd 3 [0, 10] (some (4, 1, 0)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 5, 64, [[]]⟩],
    .signedAdd 3 [0, 10] (some (4, 2, 2)) 2 0 ⟨⟨[0, 1], [[8], [4]]⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 63, [[]]⟩],
    .signedAdd 3 [0, 16] (some (4, 1, 0)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], [18]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 6, 63, [[]]⟩],
    .signedEnd 6 [0, 16] (some (4, 1, 0)) ⟨⟨[0, 1], [[], [10]]⟩, ⟨[0, 1], [[2, 10], [18]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_0_59_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 59 default).2.2
    EM_0_59_1.1 true (samePerms.contains EM_0_59_1.1) EM_0_59_1.2.1 EM_0_59_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_59 : List PEnt := [EM_0_59_0, EM_0_59_1]

theorem CM_0_59_ok : covM (Nat.blt 59 survO.length) (survM.getD 0 default).1 (survB.getD 59 default).1 (survM.getD 0 default).2.2
      (survB.getD 59 default).2.2 CM_0_59 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 59 default).2.2 CM_0_59 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_59, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_0_59_0
  · exact VM_0_59_1

def EM_0_60_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_60_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 60 default).2.2
    EM_0_60_0.1 true (samePerms.contains EM_0_60_0.1) EM_0_60_0.2.1 EM_0_60_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_60_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_60_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 60 default).2.2
    EM_0_60_1.1 true (samePerms.contains EM_0_60_1.1) EM_0_60_1.2.1 EM_0_60_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_60 : List PEnt := [EM_0_60_0, EM_0_60_1]

theorem CM_0_60_ok : covM (Nat.blt 60 survO.length) (survM.getD 0 default).1 (survB.getD 60 default).1 (survM.getD 0 default).2.2
      (survB.getD 60 default).2.2 CM_0_60 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 60 default).2.2 CM_0_60 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_60, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_0_60_0
  · exact VM_0_60_1

def EM_0_61_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_61_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 61 default).2.2
    EM_0_61_0.1 true (samePerms.contains EM_0_61_0.1) EM_0_61_0.2.1 EM_0_61_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_61_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_61_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 61 default).2.2
    EM_0_61_1.1 true (samePerms.contains EM_0_61_1.1) EM_0_61_1.2.1 EM_0_61_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_61 : List PEnt := [EM_0_61_0, EM_0_61_1]

theorem CM_0_61_ok : covM (Nat.blt 61 survO.length) (survM.getD 0 default).1 (survB.getD 61 default).1 (survM.getD 0 default).2.2
      (survB.getD 61 default).2.2 CM_0_61 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 61 default).2.2 CM_0_61 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_61, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_0_61_0
  · exact VM_0_61_1

def EM_0_62_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 12 [0, 1] (some (3, 1, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 15 [0, 1] (some (2, 4, 0)) 4 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 19], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 15 [0, 1] (some (0, 1, 3)) 1 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 10]]⟩⟩ [⟨(some 0), 2, 63, [[]]⟩],
    .signedEnd 6 [0, 2] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_0_62_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 62 default).2.2
    EM_0_62_0.1 true (samePerms.contains EM_0_62_0.1) EM_0_62_0.2.1 EM_0_62_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_62_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 4, 2)) 3 2 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 8 [0, 1] (some (3, 4, 2)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 12 [0, 1] (some (3, 4, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 17 [0, 1] (some (3, 1, 2)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 6 [0, 2] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [14]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_0_62_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 62 default).2.2
    EM_0_62_1.1 true (samePerms.contains EM_0_62_1.1) EM_0_62_1.2.1 EM_0_62_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_62 : List PEnt := [EM_0_62_0, EM_0_62_1]

theorem CM_0_62_ok : covM (Nat.blt 62 survO.length) (survM.getD 0 default).1 (survB.getD 62 default).1 (survM.getD 0 default).2.2
      (survB.getD 62 default).2.2 CM_0_62 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 62 default).2.2 CM_0_62 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_62, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_0_62_0
  · exact VM_0_62_1

def EM_0_63_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_63_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 63 default).2.2
    EM_0_63_0.1 true (samePerms.contains EM_0_63_0.1) EM_0_63_0.2.1 EM_0_63_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_63_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_63_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 63 default).2.2
    EM_0_63_1.1 true (samePerms.contains EM_0_63_1.1) EM_0_63_1.2.1 EM_0_63_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_63 : List PEnt := [EM_0_63_0, EM_0_63_1]

theorem CM_0_63_ok : covM (Nat.blt 63 survO.length) (survM.getD 0 default).1 (survB.getD 63 default).1 (survM.getD 0 default).2.2
      (survB.getD 63 default).2.2 CM_0_63 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 63 default).2.2 CM_0_63 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_63, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_0_63_0
  · exact VM_0_63_1

def EM_0_64_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_64_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 64 default).2.2
    EM_0_64_0.1 true (samePerms.contains EM_0_64_0.1) EM_0_64_0.2.1 EM_0_64_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_64_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [6, 4]])
theorem VM_0_64_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 64 default).2.2
    EM_0_64_1.1 true (samePerms.contains EM_0_64_1.1) EM_0_64_1.2.1 EM_0_64_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_64 : List PEnt := [EM_0_64_0, EM_0_64_1]

theorem CM_0_64_ok : covM (Nat.blt 64 survO.length) (survM.getD 0 default).1 (survB.getD 64 default).1 (survM.getD 0 default).2.2
      (survB.getD 64 default).2.2 CM_0_64 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 64 default).2.2 CM_0_64 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_64, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_0_64_0
  · exact VM_0_64_1

end P20.E138
