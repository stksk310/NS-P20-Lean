module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_16_35_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 8 [0, 1] (some (0, 2, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 16 [0, 1] (some (2, 4, 0)) 3 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 17 [0, 1] (some (0, 2, 0)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 18 [0, 1] (some (0, 2, 0)) 3 10 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 17], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 8 [0, 2] (some (0, 3, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 18 [0, 2] (some (0, 3, 0)) 3 10 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 17], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedEnd 6 [0, 3] (some (3, 0, 3)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_16_35_0 : checkPairCase (survM.getD 16 default).2.2 (survB.getD 35 default).2.2
    EM_16_35_0.1 true (samePerms.contains EM_16_35_0.1) EM_16_35_0.2.1 EM_16_35_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_16_35_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 8 [0, 1] (some (0, 2, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 15 [0, 1] (some (2, 4, 0)) 4 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 17 [0, 1] (some (0, 2, 0)) 3 10 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 18 [0, 1] (some (0, 2, 0)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 17], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 8 [0, 2] (some (0, 3, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 17 [0, 2] (some (0, 3, 0)) 3 10 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedEnd 6 [0, 3] (some (3, 0, 3)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_16_35_1 : checkPairCase (survM.getD 16 default).2.2 (survB.getD 35 default).2.2
    EM_16_35_1.1 true (samePerms.contains EM_16_35_1.1) EM_16_35_1.2.1 EM_16_35_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_16_35 : List PEnt := [EM_16_35_0, EM_16_35_1]

theorem CM_16_35_ok : covM (Nat.blt 35 survO.length) (survM.getD 16 default).1 (survB.getD 35 default).1 (survM.getD 16 default).2.2
      (survB.getD 35 default).2.2 CM_16_35 = true ∧
    ValidM (survM.getD 16 default).2.2 (survB.getD 35 default).2.2 CM_16_35 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_16_35, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_16_35_0
  · exact VM_16_35_1

def EM_16_36_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 8 [0, 1] (some (0, 2, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 16 [0, 1] (some (2, 4, 0)) 3 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 18 [0, 1] (some (0, 2, 0)) 3 11 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 17], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 8 [0, 2] (some (0, 3, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 18 [0, 2] (some (0, 3, 0)) 3 11 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 17], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedEnd 6 [0, 3] (some (3, 0, 3)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_16_36_0 : checkPairCase (survM.getD 16 default).2.2 (survB.getD 36 default).2.2
    EM_16_36_0.1 true (samePerms.contains EM_16_36_0.1) EM_16_36_0.2.1 EM_16_36_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_16_36_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 8 [0, 1] (some (0, 2, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 15 [0, 1] (some (2, 4, 0)) 4 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 18 [0, 1] (some (0, 2, 0)) 4 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 17], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 8 [0, 2] (some (0, 3, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedEnd 6 [0, 3] (some (3, 0, 3)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_16_36_1 : checkPairCase (survM.getD 16 default).2.2 (survB.getD 36 default).2.2
    EM_16_36_1.1 true (samePerms.contains EM_16_36_1.1) EM_16_36_1.2.1 EM_16_36_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_16_36 : List PEnt := [EM_16_36_0, EM_16_36_1]

theorem CM_16_36_ok : covM (Nat.blt 36 survO.length) (survM.getD 16 default).1 (survB.getD 36 default).1 (survM.getD 16 default).2.2
      (survB.getD 36 default).2.2 CM_16_36 = true ∧
    ValidM (survM.getD 16 default).2.2 (survB.getD 36 default).2.2 CM_16_36 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_16_36, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_16_36_0
  · exact VM_16_36_1

def EM_16_37_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 8 [0, 1] (some (0, 2, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 17 [0, 1] (some (2, 4, 0)) 3 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 18 [0, 1] (some (0, 2, 0)) 3 10 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 17], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 8 [0, 2] (some (0, 3, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 18 [0, 2] (some (0, 3, 0)) 3 10 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 17], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedEnd 6 [0, 3] (some (3, 0, 3)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_16_37_0 : checkPairCase (survM.getD 16 default).2.2 (survB.getD 37 default).2.2
    EM_16_37_0.1 true (samePerms.contains EM_16_37_0.1) EM_16_37_0.2.1 EM_16_37_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_16_37_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 0 1 [14, 12]])
theorem VM_16_37_1 : checkPairCase (survM.getD 16 default).2.2 (survB.getD 37 default).2.2
    EM_16_37_1.1 true (samePerms.contains EM_16_37_1.1) EM_16_37_1.2.1 EM_16_37_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_16_37 : List PEnt := [EM_16_37_0, EM_16_37_1]

theorem CM_16_37_ok : covM (Nat.blt 37 survO.length) (survM.getD 16 default).1 (survB.getD 37 default).1 (survM.getD 16 default).2.2
      (survB.getD 37 default).2.2 CM_16_37 = true ∧
    ValidM (survM.getD 16 default).2.2 (survB.getD 37 default).2.2 CM_16_37 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_16_37, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_16_37_0
  · exact VM_16_37_1

def EM_16_38_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 8 [0, 1] (some (0, 2, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 17 [0, 1] (some (2, 4, 0)) 3 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 17], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 18 [0, 1] (some (0, 2, 0)) 3 10 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 19], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 8 [0, 2] (some (0, 3, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 18 [0, 2] (some (0, 3, 0)) 3 10 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 19], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedEnd 6 [0, 3] (some (3, 0, 3)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_16_38_0 : checkPairCase (survM.getD 16 default).2.2 (survB.getD 38 default).2.2
    EM_16_38_0.1 true (samePerms.contains EM_16_38_0.1) EM_16_38_0.2.1 EM_16_38_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_16_38_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 8 [0, 1] (some (0, 2, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 16 [0, 1] (some (2, 4, 0)) 4 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 17], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 16 [0, 1] (some (0, 3, 3)) 4 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 17], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 18 [0, 1] (some (0, 2, 0)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 19], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 2] (some (0, 3, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [10]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_16_38_1 : checkPairCase (survM.getD 16 default).2.2 (survB.getD 38 default).2.2
    EM_16_38_1.1 true (samePerms.contains EM_16_38_1.1) EM_16_38_1.2.1 EM_16_38_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_16_38 : List PEnt := [EM_16_38_0, EM_16_38_1]

theorem CM_16_38_ok : covM (Nat.blt 38 survO.length) (survM.getD 16 default).1 (survB.getD 38 default).1 (survM.getD 16 default).2.2
      (survB.getD 38 default).2.2 CM_16_38 = true ∧
    ValidM (survM.getD 16 default).2.2 (survB.getD 38 default).2.2 CM_16_38 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_16_38, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_16_38_0
  · exact VM_16_38_1

def EM_16_39_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 8 [0, 1] (some (0, 2, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 1] (some (2, 0, 0)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 1] (some (3, 4, 3)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 2] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [22]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_16_39_0 : checkPairCase (survM.getD 16 default).2.2 (survB.getD 39 default).2.2
    EM_16_39_0.1 true (samePerms.contains EM_16_39_0.1) EM_16_39_0.2.1 EM_16_39_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_16_39_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 8 [0, 1] (some (0, 2, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 1] (some (2, 0, 0)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 1] (some (4, 3, 3)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 2] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [11]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_16_39_1 : checkPairCase (survM.getD 16 default).2.2 (survB.getD 39 default).2.2
    EM_16_39_1.1 true (samePerms.contains EM_16_39_1.1) EM_16_39_1.2.1 EM_16_39_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_16_39 : List PEnt := [EM_16_39_0, EM_16_39_1]

theorem CM_16_39_ok : covM (Nat.blt 39 survO.length) (survM.getD 16 default).1 (survB.getD 39 default).1 (survM.getD 16 default).2.2
      (survB.getD 39 default).2.2 CM_16_39 = true ∧
    ValidM (survM.getD 16 default).2.2 (survB.getD 39 default).2.2 CM_16_39 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_16_39, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_16_39_0
  · exact VM_16_39_1

def EM_16_40_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 1 1 [21, 19]])
theorem VM_16_40_0 : checkPairCase (survM.getD 16 default).2.2 (survB.getD 40 default).2.2
    EM_16_40_0.1 true (samePerms.contains EM_16_40_0.1) EM_16_40_0.2.1 EM_16_40_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_16_40_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 1 1 [19, 17]])
theorem VM_16_40_1 : checkPairCase (survM.getD 16 default).2.2 (survB.getD 40 default).2.2
    EM_16_40_1.1 true (samePerms.contains EM_16_40_1.1) EM_16_40_1.2.1 EM_16_40_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_16_40 : List PEnt := [EM_16_40_0, EM_16_40_1]

theorem CM_16_40_ok : covM (Nat.blt 40 survO.length) (survM.getD 16 default).1 (survB.getD 40 default).1 (survM.getD 16 default).2.2
      (survB.getD 40 default).2.2 CM_16_40 = true ∧
    ValidM (survM.getD 16 default).2.2 (survB.getD 40 default).2.2 CM_16_40 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_16_40, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_16_40_0
  · exact VM_16_40_1

end P20.E138
