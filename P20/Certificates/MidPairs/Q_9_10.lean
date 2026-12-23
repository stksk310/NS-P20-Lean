module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_9_37_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_37_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 37 default).2.2
    EM_9_37_0.1 true (samePerms.contains EM_9_37_0.1) EM_9_37_0.2.1 EM_9_37_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_37_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_37_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 37 default).2.2
    EM_9_37_1.1 true (samePerms.contains EM_9_37_1.1) EM_9_37_1.2.1 EM_9_37_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_37 : List PEnt := [EM_9_37_0, EM_9_37_1]

theorem CM_9_37_ok : covM (Nat.blt 37 survO.length) (survM.getD 9 default).1 (survB.getD 37 default).1 (survM.getD 9 default).2.2
      (survB.getD 37 default).2.2 CM_9_37 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 37 default).2.2 CM_9_37 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_37, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_9_37_0
  · exact VM_9_37_1

def EM_9_38_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_38_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 38 default).2.2
    EM_9_38_0.1 true (samePerms.contains EM_9_38_0.1) EM_9_38_0.2.1 EM_9_38_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_38_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_38_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 38 default).2.2
    EM_9_38_1.1 true (samePerms.contains EM_9_38_1.1) EM_9_38_1.2.1 EM_9_38_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_38 : List PEnt := [EM_9_38_0, EM_9_38_1]

theorem CM_9_38_ok : covM (Nat.blt 38 survO.length) (survM.getD 9 default).1 (survB.getD 38 default).1 (survM.getD 9 default).2.2
      (survB.getD 38 default).2.2 CM_9_38 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 38 default).2.2 CM_9_38 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_38, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_9_38_0
  · exact VM_9_38_1

def EM_9_39_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 4 [0, 1] (some (0, 4, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 5 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_39_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 39 default).2.2
    EM_9_39_0.1 true (samePerms.contains EM_9_39_0.1) EM_9_39_0.2.1 EM_9_39_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_39_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 4 [0, 1] (some (0, 3, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 5 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_39_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 39 default).2.2
    EM_9_39_1.1 true (samePerms.contains EM_9_39_1.1) EM_9_39_1.2.1 EM_9_39_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_39 : List PEnt := [EM_9_39_0, EM_9_39_1]

theorem CM_9_39_ok : covM (Nat.blt 39 survO.length) (survM.getD 9 default).1 (survB.getD 39 default).1 (survM.getD 9 default).2.2
      (survB.getD 39 default).2.2 CM_9_39 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 39 default).2.2 CM_9_39 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_39, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_9_39_0
  · exact VM_9_39_1

def EM_9_40_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 1 1 [21, 19]])
theorem VM_9_40_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 40 default).2.2
    EM_9_40_0.1 true (samePerms.contains EM_9_40_0.1) EM_9_40_0.2.1 EM_9_40_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_40_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 1 1 [19, 17]])
theorem VM_9_40_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 40 default).2.2
    EM_9_40_1.1 true (samePerms.contains EM_9_40_1.1) EM_9_40_1.2.1 EM_9_40_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_40 : List PEnt := [EM_9_40_0, EM_9_40_1]

theorem CM_9_40_ok : covM (Nat.blt 40 survO.length) (survM.getD 9 default).1 (survB.getD 40 default).1 (survM.getD 9 default).2.2
      (survB.getD 40 default).2.2 CM_9_40 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 40 default).2.2 CM_9_40 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_40, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_9_40_0
  · exact VM_9_40_1

def EM_9_41_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 4 [0, 1] (some (0, 4, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 5 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_41_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 41 default).2.2
    EM_9_41_0.1 true (samePerms.contains EM_9_41_0.1) EM_9_41_0.2.1 EM_9_41_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_41_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 4 [0, 1] (some (0, 3, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 5 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_41_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 41 default).2.2
    EM_9_41_1.1 true (samePerms.contains EM_9_41_1.1) EM_9_41_1.2.1 EM_9_41_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_41 : List PEnt := [EM_9_41_0, EM_9_41_1]

theorem CM_9_41_ok : covM (Nat.blt 41 survO.length) (survM.getD 9 default).1 (survB.getD 41 default).1 (survM.getD 9 default).2.2
      (survB.getD 41 default).2.2 CM_9_41 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 41 default).2.2 CM_9_41 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_41, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_9_41_0
  · exact VM_9_41_1

def EM_9_42_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 4 [0, 1] (some (0, 3, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_42_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 42 default).2.2
    EM_9_42_0.1 true (samePerms.contains EM_9_42_0.1) EM_9_42_0.2.1 EM_9_42_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_42_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 4 [0, 1] (some (0, 4, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_42_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 42 default).2.2
    EM_9_42_1.1 true (samePerms.contains EM_9_42_1.1) EM_9_42_1.2.1 EM_9_42_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_42 : List PEnt := [EM_9_42_0, EM_9_42_1]

theorem CM_9_42_ok : covM (Nat.blt 42 survO.length) (survM.getD 9 default).1 (survB.getD 42 default).1 (survM.getD 9 default).2.2
      (survB.getD 42 default).2.2 CM_9_42 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 42 default).2.2 CM_9_42 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_42, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_9_42_0
  · exact VM_9_42_1

end P20.E138
