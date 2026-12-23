module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_2_61_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [18, 16]])
theorem VM_2_61_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 61 default).2.2
    EM_2_61_0.1 true (samePerms.contains EM_2_61_0.1) EM_2_61_0.2.1 EM_2_61_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_61_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [18, 16]])
theorem VM_2_61_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 61 default).2.2
    EM_2_61_1.1 true (samePerms.contains EM_2_61_1.1) EM_2_61_1.2.1 EM_2_61_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_61 : List PEnt := [EM_2_61_0, EM_2_61_1]

theorem CM_2_61_ok : covM (Nat.blt 61 survO.length) (survM.getD 2 default).1 (survB.getD 61 default).1 (survM.getD 2 default).2.2
      (survB.getD 61 default).2.2 CM_2_61 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 61 default).2.2 CM_2_61 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_61, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_2_61_0
  · exact VM_2_61_1

def EM_2_62_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 2, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 5 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 13 [0, 1] (some (4, 3, 0)) 4 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 5 [0, 3] (some (3, 0, 3)) 0 0 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 13 [0, 3] (some (2, 0, 0)) 4 5 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 5 [0, 4] (some (4, 0, 2)) ⟨⟨[0, 1], [[], [2]]⟩, ⟨[0, 1], [[2, 8], [4]]⟩, ⟨[0, 1], [[], [3]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_62_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 62 default).2.2
    EM_2_62_0.1 true (samePerms.contains EM_2_62_0.1) EM_2_62_0.2.1 EM_2_62_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_62_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 5 [0, 1] (some (1, 2, 2)) 2 0 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_62_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 62 default).2.2
    EM_2_62_1.1 true (samePerms.contains EM_2_62_1.1) EM_2_62_1.2.1 EM_2_62_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_62 : List PEnt := [EM_2_62_0, EM_2_62_1]

theorem CM_2_62_ok : covM (Nat.blt 62 survO.length) (survM.getD 2 default).1 (survB.getD 62 default).1 (survM.getD 2 default).2.2
      (survB.getD 62 default).2.2 CM_2_62 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 62 default).2.2 CM_2_62 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_62, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_2_62_0
  · exact VM_2_62_1

def EM_2_63_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [14, 12]])
theorem VM_2_63_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 63 default).2.2
    EM_2_63_0.1 true (samePerms.contains EM_2_63_0.1) EM_2_63_0.2.1 EM_2_63_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_63_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [14, 12]])
theorem VM_2_63_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 63 default).2.2
    EM_2_63_1.1 true (samePerms.contains EM_2_63_1.1) EM_2_63_1.2.1 EM_2_63_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_63 : List PEnt := [EM_2_63_0, EM_2_63_1]

theorem CM_2_63_ok : covM (Nat.blt 63 survO.length) (survM.getD 2 default).1 (survB.getD 63 default).1 (survM.getD 2 default).2.2
      (survB.getD 63 default).2.2 CM_2_63 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 63 default).2.2 CM_2_63 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_63, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_2_63_0
  · exact VM_2_63_1

def EM_2_64_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [18, 16]])
theorem VM_2_64_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 64 default).2.2
    EM_2_64_0.1 true (samePerms.contains EM_2_64_0.1) EM_2_64_0.2.1 EM_2_64_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_64_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [18, 16]])
theorem VM_2_64_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 64 default).2.2
    EM_2_64_1.1 true (samePerms.contains EM_2_64_1.1) EM_2_64_1.2.1 EM_2_64_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_64 : List PEnt := [EM_2_64_0, EM_2_64_1]

theorem CM_2_64_ok : covM (Nat.blt 64 survO.length) (survM.getD 2 default).1 (survB.getD 64 default).1 (survM.getD 2 default).2.2
      (survB.getD 64 default).2.2 CM_2_64 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 64 default).2.2 CM_2_64 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_64, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_2_64_0
  · exact VM_2_64_1

def EM_2_65_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [14, 12]])
theorem VM_2_65_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 65 default).2.2
    EM_2_65_0.1 true (samePerms.contains EM_2_65_0.1) EM_2_65_0.2.1 EM_2_65_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_65_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [14, 12]])
theorem VM_2_65_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 65 default).2.2
    EM_2_65_1.1 true (samePerms.contains EM_2_65_1.1) EM_2_65_1.2.1 EM_2_65_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_65 : List PEnt := [EM_2_65_0, EM_2_65_1]

theorem CM_2_65_ok : covM (Nat.blt 65 survO.length) (survM.getD 2 default).1 (survB.getD 65 default).1 (survM.getD 2 default).2.2
      (survB.getD 65 default).2.2 CM_2_65 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 65 default).2.2 CM_2_65 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_65, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_2_65_0
  · exact VM_2_65_1

def EM_2_66_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [18, 16]])
theorem VM_2_66_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 66 default).2.2
    EM_2_66_0.1 true (samePerms.contains EM_2_66_0.1) EM_2_66_0.2.1 EM_2_66_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_66_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [18, 16]])
theorem VM_2_66_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 66 default).2.2
    EM_2_66_1.1 true (samePerms.contains EM_2_66_1.1) EM_2_66_1.2.1 EM_2_66_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_66 : List PEnt := [EM_2_66_0, EM_2_66_1]

theorem CM_2_66_ok : covM (Nat.blt 66 survO.length) (survM.getD 2 default).1 (survB.getD 66 default).1 (survM.getD 2 default).2.2
      (survB.getD 66 default).2.2 CM_2_66 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 66 default).2.2 CM_2_66 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_66, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_2_66_0
  · exact VM_2_66_1

end P20.E138
