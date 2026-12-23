module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_10_58_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_10_58_0 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 58 default).2.2
    EM_10_58_0.1 true (samePerms.contains EM_10_58_0.1) EM_10_58_0.2.1 EM_10_58_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_10_58_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (4, 2, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_10_58_1 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 58 default).2.2
    EM_10_58_1.1 true (samePerms.contains EM_10_58_1.1) EM_10_58_1.2.1 EM_10_58_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_10_58 : List PEnt := [EM_10_58_0, EM_10_58_1]

theorem CM_10_58_ok : covM (Nat.blt 58 survO.length) (survM.getD 10 default).1 (survB.getD 58 default).1 (survM.getD 10 default).2.2
      (survB.getD 58 default).2.2 CM_10_58 = true ∧
    ValidM (survM.getD 10 default).2.2 (survB.getD 58 default).2.2 CM_10_58 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_10_58, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_10_58_0
  · exact VM_10_58_1

def EM_10_59_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_10_59_0 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 59 default).2.2
    EM_10_59_0.1 true (samePerms.contains EM_10_59_0.1) EM_10_59_0.2.1 EM_10_59_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_10_59_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (4, 2, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_10_59_1 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 59 default).2.2
    EM_10_59_1.1 true (samePerms.contains EM_10_59_1.1) EM_10_59_1.2.1 EM_10_59_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_10_59 : List PEnt := [EM_10_59_0, EM_10_59_1]

theorem CM_10_59_ok : covM (Nat.blt 59 survO.length) (survM.getD 10 default).1 (survB.getD 59 default).1 (survM.getD 10 default).2.2
      (survB.getD 59 default).2.2 CM_10_59 = true ∧
    ValidM (survM.getD 10 default).2.2 (survB.getD 59 default).2.2 CM_10_59 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_10_59, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_10_59_0
  · exact VM_10_59_1

def EM_10_60_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [14, 12]])
theorem VM_10_60_0 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 60 default).2.2
    EM_10_60_0.1 true (samePerms.contains EM_10_60_0.1) EM_10_60_0.2.1 EM_10_60_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_10_60_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [14, 12]])
theorem VM_10_60_1 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 60 default).2.2
    EM_10_60_1.1 true (samePerms.contains EM_10_60_1.1) EM_10_60_1.2.1 EM_10_60_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_10_60 : List PEnt := [EM_10_60_0, EM_10_60_1]

theorem CM_10_60_ok : covM (Nat.blt 60 survO.length) (survM.getD 10 default).1 (survB.getD 60 default).1 (survM.getD 10 default).2.2
      (survB.getD 60 default).2.2 CM_10_60 = true ∧
    ValidM (survM.getD 10 default).2.2 (survB.getD 60 default).2.2 CM_10_60 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_10_60, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_10_60_0
  · exact VM_10_60_1

def EM_10_61_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [18, 16]])
theorem VM_10_61_0 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 61 default).2.2
    EM_10_61_0.1 true (samePerms.contains EM_10_61_0.1) EM_10_61_0.2.1 EM_10_61_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_10_61_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [18, 16]])
theorem VM_10_61_1 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 61 default).2.2
    EM_10_61_1.1 true (samePerms.contains EM_10_61_1.1) EM_10_61_1.2.1 EM_10_61_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_10_61 : List PEnt := [EM_10_61_0, EM_10_61_1]

theorem CM_10_61_ok : covM (Nat.blt 61 survO.length) (survM.getD 10 default).1 (survB.getD 61 default).1 (survM.getD 10 default).2.2
      (survB.getD 61 default).2.2 CM_10_61 = true ∧
    ValidM (survM.getD 10 default).2.2 (survB.getD 61 default).2.2 CM_10_61 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_10_61, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_10_61_0
  · exact VM_10_61_1

def EM_10_62_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 5 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 4, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_10_62_0 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 62 default).2.2
    EM_10_62_0.1 true (samePerms.contains EM_10_62_0.1) EM_10_62_0.2.1 EM_10_62_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_10_62_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (4, 2, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 5 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_10_62_1 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 62 default).2.2
    EM_10_62_1.1 true (samePerms.contains EM_10_62_1.1) EM_10_62_1.2.1 EM_10_62_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_10_62 : List PEnt := [EM_10_62_0, EM_10_62_1]

theorem CM_10_62_ok : covM (Nat.blt 62 survO.length) (survM.getD 10 default).1 (survB.getD 62 default).1 (survM.getD 10 default).2.2
      (survB.getD 62 default).2.2 CM_10_62 = true ∧
    ValidM (survM.getD 10 default).2.2 (survB.getD 62 default).2.2 CM_10_62 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_10_62, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_10_62_0
  · exact VM_10_62_1

def EM_10_63_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [14, 12]])
theorem VM_10_63_0 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 63 default).2.2
    EM_10_63_0.1 true (samePerms.contains EM_10_63_0.1) EM_10_63_0.2.1 EM_10_63_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_10_63_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [14, 12]])
theorem VM_10_63_1 : checkPairCase (survM.getD 10 default).2.2 (survB.getD 63 default).2.2
    EM_10_63_1.1 true (samePerms.contains EM_10_63_1.1) EM_10_63_1.2.1 EM_10_63_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_10_63 : List PEnt := [EM_10_63_0, EM_10_63_1]

theorem CM_10_63_ok : covM (Nat.blt 63 survO.length) (survM.getD 10 default).1 (survB.getD 63 default).1 (survM.getD 10 default).2.2
      (survB.getD 63 default).2.2 CM_10_63 = true ∧
    ValidM (survM.getD 10 default).2.2 (survB.getD 63 default).2.2 CM_10_63 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_10_63, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_10_63_0
  · exact VM_10_63_1

end P20.E138
