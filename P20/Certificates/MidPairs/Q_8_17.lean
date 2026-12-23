module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_8_40_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 1 1 [21, 19]])
theorem VM_8_40_0 : checkPairCase (survM.getD 8 default).2.2 (survB.getD 40 default).2.2
    EM_8_40_0.1 true (samePerms.contains EM_8_40_0.1) EM_8_40_0.2.1 EM_8_40_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_8_40_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 1 1 [19, 17]])
theorem VM_8_40_1 : checkPairCase (survM.getD 8 default).2.2 (survB.getD 40 default).2.2
    EM_8_40_1.1 true (samePerms.contains EM_8_40_1.1) EM_8_40_1.2.1 EM_8_40_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_8_40 : List PEnt := [EM_8_40_0, EM_8_40_1]

theorem CM_8_40_ok : covM (Nat.blt 40 survO.length) (survM.getD 8 default).1 (survB.getD 40 default).1 (survM.getD 8 default).2.2
      (survB.getD 40 default).2.2 CM_8_40 = true ∧
    ValidM (survM.getD 8 default).2.2 (survB.getD 40 default).2.2 CM_8_40 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_8_40, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_8_40_0
  · exact VM_8_40_1

def EM_8_41_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_8_41_0 : checkPairCase (survM.getD 8 default).2.2 (survB.getD 41 default).2.2
    EM_8_41_0.1 true (samePerms.contains EM_8_41_0.1) EM_8_41_0.2.1 EM_8_41_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_8_41_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_8_41_1 : checkPairCase (survM.getD 8 default).2.2 (survB.getD 41 default).2.2
    EM_8_41_1.1 true (samePerms.contains EM_8_41_1.1) EM_8_41_1.2.1 EM_8_41_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_8_41 : List PEnt := [EM_8_41_0, EM_8_41_1]

theorem CM_8_41_ok : covM (Nat.blt 41 survO.length) (survM.getD 8 default).1 (survB.getD 41 default).1 (survM.getD 8 default).2.2
      (survB.getD 41 default).2.2 CM_8_41 = true ∧
    ValidM (survM.getD 8 default).2.2 (survB.getD 41 default).2.2 CM_8_41 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_8_41, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_8_41_0
  · exact VM_8_41_1

def EM_8_42_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_8_42_0 : checkPairCase (survM.getD 8 default).2.2 (survB.getD 42 default).2.2
    EM_8_42_0.1 true (samePerms.contains EM_8_42_0.1) EM_8_42_0.2.1 EM_8_42_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_8_42_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_8_42_1 : checkPairCase (survM.getD 8 default).2.2 (survB.getD 42 default).2.2
    EM_8_42_1.1 true (samePerms.contains EM_8_42_1.1) EM_8_42_1.2.1 EM_8_42_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_8_42 : List PEnt := [EM_8_42_0, EM_8_42_1]

theorem CM_8_42_ok : covM (Nat.blt 42 survO.length) (survM.getD 8 default).1 (survB.getD 42 default).1 (survM.getD 8 default).2.2
      (survB.getD 42 default).2.2 CM_8_42 = true ∧
    ValidM (survM.getD 8 default).2.2 (survB.getD 42 default).2.2 CM_8_42 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_8_42, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_8_42_0
  · exact VM_8_42_1

def EM_8_43_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_8_43_0 : checkPairCase (survM.getD 8 default).2.2 (survB.getD 43 default).2.2
    EM_8_43_0.1 true (samePerms.contains EM_8_43_0.1) EM_8_43_0.2.1 EM_8_43_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_8_43_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_8_43_1 : checkPairCase (survM.getD 8 default).2.2 (survB.getD 43 default).2.2
    EM_8_43_1.1 true (samePerms.contains EM_8_43_1.1) EM_8_43_1.2.1 EM_8_43_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_8_43 : List PEnt := [EM_8_43_0, EM_8_43_1]

theorem CM_8_43_ok : covM (Nat.blt 43 survO.length) (survM.getD 8 default).1 (survB.getD 43 default).1 (survM.getD 8 default).2.2
      (survB.getD 43 default).2.2 CM_8_43 = true ∧
    ValidM (survM.getD 8 default).2.2 (survB.getD 43 default).2.2 CM_8_43 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_8_43, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_8_43_0
  · exact VM_8_43_1

def EM_8_44_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_8_44_0 : checkPairCase (survM.getD 8 default).2.2 (survB.getD 44 default).2.2
    EM_8_44_0.1 true (samePerms.contains EM_8_44_0.1) EM_8_44_0.2.1 EM_8_44_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_8_44_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_8_44_1 : checkPairCase (survM.getD 8 default).2.2 (survB.getD 44 default).2.2
    EM_8_44_1.1 true (samePerms.contains EM_8_44_1.1) EM_8_44_1.2.1 EM_8_44_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_8_44 : List PEnt := [EM_8_44_0, EM_8_44_1]

theorem CM_8_44_ok : covM (Nat.blt 44 survO.length) (survM.getD 8 default).1 (survB.getD 44 default).1 (survM.getD 8 default).2.2
      (survB.getD 44 default).2.2 CM_8_44 = true ∧
    ValidM (survM.getD 8 default).2.2 (survB.getD 44 default).2.2 CM_8_44 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_8_44, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_8_44_0
  · exact VM_8_44_1

def EM_8_45_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_8_45_0 : checkPairCase (survM.getD 8 default).2.2 (survB.getD 45 default).2.2
    EM_8_45_0.1 true (samePerms.contains EM_8_45_0.1) EM_8_45_0.2.1 EM_8_45_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_8_45_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_8_45_1 : checkPairCase (survM.getD 8 default).2.2 (survB.getD 45 default).2.2
    EM_8_45_1.1 true (samePerms.contains EM_8_45_1.1) EM_8_45_1.2.1 EM_8_45_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_8_45 : List PEnt := [EM_8_45_0, EM_8_45_1]

theorem CM_8_45_ok : covM (Nat.blt 45 survO.length) (survM.getD 8 default).1 (survB.getD 45 default).1 (survM.getD 8 default).2.2
      (survB.getD 45 default).2.2 CM_8_45 = true ∧
    ValidM (survM.getD 8 default).2.2 (survB.getD 45 default).2.2 CM_8_45 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_8_45, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_8_45_0
  · exact VM_8_45_1

end P20.E138
