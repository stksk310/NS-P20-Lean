module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_2_55_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 2, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_55_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 55 default).2.2
    EM_2_55_0.1 true (samePerms.contains EM_2_55_0.1) EM_2_55_0.2.1 EM_2_55_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_55_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_55_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 55 default).2.2
    EM_2_55_1.1 true (samePerms.contains EM_2_55_1.1) EM_2_55_1.2.1 EM_2_55_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_55 : List PEnt := [EM_2_55_0, EM_2_55_1]

theorem CM_2_55_ok : covM (Nat.blt 55 survO.length) (survM.getD 2 default).1 (survB.getD 55 default).1 (survM.getD 2 default).2.2
      (survB.getD 55 default).2.2 CM_2_55 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 55 default).2.2 CM_2_55 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_55, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_2_55_0
  · exact VM_2_55_1

def EM_2_56_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [20, 18]])
theorem VM_2_56_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 56 default).2.2
    EM_2_56_0.1 true (samePerms.contains EM_2_56_0.1) EM_2_56_0.2.1 EM_2_56_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_56_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_56_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 56 default).2.2
    EM_2_56_1.1 true (samePerms.contains EM_2_56_1.1) EM_2_56_1.2.1 EM_2_56_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_56 : List PEnt := [EM_2_56_0, EM_2_56_1]

theorem CM_2_56_ok : covM (Nat.blt 56 survO.length) (survM.getD 2 default).1 (survB.getD 56 default).1 (survM.getD 2 default).2.2
      (survB.getD 56 default).2.2 CM_2_56 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 56 default).2.2 CM_2_56 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_56, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_2_56_0
  · exact VM_2_56_1

def EM_2_57_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 2, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_57_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 57 default).2.2
    EM_2_57_0.1 true (samePerms.contains EM_2_57_0.1) EM_2_57_0.2.1 EM_2_57_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_57_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_57_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 57 default).2.2
    EM_2_57_1.1 true (samePerms.contains EM_2_57_1.1) EM_2_57_1.2.1 EM_2_57_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_57 : List PEnt := [EM_2_57_0, EM_2_57_1]

theorem CM_2_57_ok : covM (Nat.blt 57 survO.length) (survM.getD 2 default).1 (survB.getD 57 default).1 (survM.getD 2 default).2.2
      (survB.getD 57 default).2.2 CM_2_57 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 57 default).2.2 CM_2_57 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_57, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_2_57_0
  · exact VM_2_57_1

def EM_2_58_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 2, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_58_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 58 default).2.2
    EM_2_58_0.1 true (samePerms.contains EM_2_58_0.1) EM_2_58_0.2.1 EM_2_58_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_58_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_58_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 58 default).2.2
    EM_2_58_1.1 true (samePerms.contains EM_2_58_1.1) EM_2_58_1.2.1 EM_2_58_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_58 : List PEnt := [EM_2_58_0, EM_2_58_1]

theorem CM_2_58_ok : covM (Nat.blt 58 survO.length) (survM.getD 2 default).1 (survB.getD 58 default).1 (survM.getD 2 default).2.2
      (survB.getD 58 default).2.2 CM_2_58 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 58 default).2.2 CM_2_58 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_58, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_2_58_0
  · exact VM_2_58_1

def EM_2_59_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 2, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_59_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 59 default).2.2
    EM_2_59_0.1 true (samePerms.contains EM_2_59_0.1) EM_2_59_0.2.1 EM_2_59_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_59_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_59_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 59 default).2.2
    EM_2_59_1.1 true (samePerms.contains EM_2_59_1.1) EM_2_59_1.2.1 EM_2_59_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_59 : List PEnt := [EM_2_59_0, EM_2_59_1]

theorem CM_2_59_ok : covM (Nat.blt 59 survO.length) (survM.getD 2 default).1 (survB.getD 59 default).1 (survM.getD 2 default).2.2
      (survB.getD 59 default).2.2 CM_2_59 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 59 default).2.2 CM_2_59 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_59, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_2_59_0
  · exact VM_2_59_1

def EM_2_60_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [14, 12]])
theorem VM_2_60_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 60 default).2.2
    EM_2_60_0.1 true (samePerms.contains EM_2_60_0.1) EM_2_60_0.2.1 EM_2_60_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_60_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [14, 12]])
theorem VM_2_60_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 60 default).2.2
    EM_2_60_1.1 true (samePerms.contains EM_2_60_1.1) EM_2_60_1.2.1 EM_2_60_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_60 : List PEnt := [EM_2_60_0, EM_2_60_1]

theorem CM_2_60_ok : covM (Nat.blt 60 survO.length) (survM.getD 2 default).1 (survB.getD 60 default).1 (survM.getD 2 default).2.2
      (survB.getD 60 default).2.2 CM_2_60 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 60 default).2.2 CM_2_60 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_60, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_2_60_0
  · exact VM_2_60_1

end P20.E138
