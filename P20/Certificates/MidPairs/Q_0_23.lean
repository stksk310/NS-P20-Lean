module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_0_34_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 12 [0, 1] (some (3, 4, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 8 [0, 2] (some (0, 3, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 17 [0, 2] (some (0, 3, 0)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 6 [0, 3] (some (3, 0, 3)) 0 0 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 10], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 3 [0, 4] (some (4, 1, 0)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 3 [0, 4] (some (4, 2, 2)) 2 0 ⟨⟨[0, 1], [[7], [2]]⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 6 [0, 4] (some (4, 0, 2)) ⟨⟨[0, 1], [[], [2]]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_0_34_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 34 default).2.2
    EM_0_34_0.1 true (samePerms.contains EM_0_34_0.1) EM_0_34_0.2.1 EM_0_34_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_34_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 12 [0, 1] (some (3, 1, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 15 [0, 1] (some (2, 4, 0)) 4 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 19], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 15 [0, 1] (some (0, 3, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 19], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 10]]⟩⟩])
theorem VM_0_34_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 34 default).2.2
    EM_0_34_1.1 true (samePerms.contains EM_0_34_1.1) EM_0_34_1.2.1 EM_0_34_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_34 : List PEnt := [EM_0_34_0, EM_0_34_1]

theorem CM_0_34_ok : covM (Nat.blt 34 survO.length) (survM.getD 0 default).1 (survB.getD 34 default).1 (survM.getD 0 default).2.2
      (survB.getD 34 default).2.2 CM_0_34 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 34 default).2.2 CM_0_34 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_34, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_0_34_0
  · exact VM_0_34_1

def EM_0_35_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [14, 12]])
theorem VM_0_35_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 35 default).2.2
    EM_0_35_0.1 true (samePerms.contains EM_0_35_0.1) EM_0_35_0.2.1 EM_0_35_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_35_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 12 [0, 1] (some (3, 1, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 15 [0, 1] (some (2, 4, 0)) 4 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 19], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 18 [0, 1] (some (0, 2, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩])
theorem VM_0_35_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 35 default).2.2
    EM_0_35_1.1 true (samePerms.contains EM_0_35_1.1) EM_0_35_1.2.1 EM_0_35_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_35 : List PEnt := [EM_0_35_0, EM_0_35_1]

theorem CM_0_35_ok : covM (Nat.blt 35 survO.length) (survM.getD 0 default).1 (survB.getD 35 default).1 (survM.getD 0 default).2.2
      (survB.getD 35 default).2.2 CM_0_35 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 35 default).2.2 CM_0_35 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_35, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_0_35_0
  · exact VM_0_35_1

def EM_0_36_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 12 [0, 1] (some (3, 4, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 17 [0, 1] (some (3, 1, 2)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 8 [0, 2] (some (0, 3, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 18 [0, 2] (some (0, 3, 0)) 3 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 6 [0, 3] (some (3, 0, 3)) 0 0 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 10], [6]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedAdd 3 [0, 4] (some (4, 1, 0)) 0 2 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 3 [0, 4] (some (4, 2, 2)) 2 0 ⟨⟨[0, 1], [[7], [2]]⟩, ⟨[0, 1], [[2, 7], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 63, [[]]⟩],
    .signedEnd 6 [0, 4] (some (4, 0, 2)) ⟨⟨[0, 1], [[], [2]]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_0_36_0 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 36 default).2.2
    EM_0_36_0.1 true (samePerms.contains EM_0_36_0.1) EM_0_36_0.2.1 EM_0_36_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_0_36_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 12 [0, 1] (some (3, 1, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 15 [0, 1] (some (2, 4, 0)) 4 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 19], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 18 [0, 1] (some (0, 2, 0)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 21], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 14]]⟩⟩])
theorem VM_0_36_1 : checkPairCase (survM.getD 0 default).2.2 (survB.getD 36 default).2.2
    EM_0_36_1.1 true (samePerms.contains EM_0_36_1.1) EM_0_36_1.2.1 EM_0_36_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_0_36 : List PEnt := [EM_0_36_0, EM_0_36_1]

theorem CM_0_36_ok : covM (Nat.blt 36 survO.length) (survM.getD 0 default).1 (survB.getD 36 default).1 (survM.getD 0 default).2.2
      (survB.getD 36 default).2.2 CM_0_36 = true ∧
    ValidM (survM.getD 0 default).2.2 (survB.getD 36 default).2.2 CM_0_36 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_0_36, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_0_36_0
  · exact VM_0_36_1

end P20.E138
