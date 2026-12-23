module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_9_19_0 : PEnt := ([0, 3, 2, 1, 4], none,
  [.signedAdd 10 [0, 1] (some (3, 1, 3)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 14 [0, 1] (some (0, 2, 3)) 2 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 14 [0, 1] (some (0, 3, 3)) 2 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 15 [0, 1] (some (4, 3, 2)) 4 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 18], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 17 [0, 1] (some (0, 2, 2)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 20], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 15 [0, 2] (some (2, 4, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 18], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 16]]⟩⟩])
theorem VM_9_19_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 19 default).2.2
    EM_9_19_0.1 true (samePerms.contains EM_9_19_0.1) EM_9_19_0.2.1 EM_9_19_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_19_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 4 [0, 1] (some (0, 4, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_19_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 19 default).2.2
    EM_9_19_1.1 true (samePerms.contains EM_9_19_1.1) EM_9_19_1.2.1 EM_9_19_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_19_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 4 [0, 1] (some (0, 3, 2)) 0 3 ⟨⟨[], []⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_19_2 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 19 default).2.2
    EM_9_19_2.1 true (samePerms.contains EM_9_19_2.1) EM_9_19_2.2.1 EM_9_19_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_19 : List PEnt := [EM_9_19_0, EM_9_19_1, EM_9_19_2]

theorem CM_9_19_ok : covM (Nat.blt 19 survO.length) (survM.getD 9 default).1 (survB.getD 19 default).1 (survM.getD 9 default).2.2
      (survB.getD 19 default).2.2 CM_9_19 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 19 default).2.2 CM_9_19 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_19, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_9_19_0
  · exact VM_9_19_1
  · exact VM_9_19_2

def EM_9_20_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_20_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 20 default).2.2
    EM_9_20_0.1 true (samePerms.contains EM_9_20_0.1) EM_9_20_0.2.1 EM_9_20_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_20_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_20_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 20 default).2.2
    EM_9_20_1.1 true (samePerms.contains EM_9_20_1.1) EM_9_20_1.2.1 EM_9_20_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_20_2 : PEnt := ([3, 2, 0, 4, 1], none,
  [.signedAdd 10 [0, 1] (some (4, 2, 3)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 13 [0, 1] (some (0, 3, 3)) 3 5 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 14 [0, 1] (some (0, 1, 3)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 20 [0, 1] (some (0, 2, 2)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 18], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 10 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩])
theorem VM_9_20_2 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 20 default).2.2
    EM_9_20_2.1 true (samePerms.contains EM_9_20_2.1) EM_9_20_2.2.1 EM_9_20_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_20 : List PEnt := [EM_9_20_0, EM_9_20_1, EM_9_20_2]

theorem CM_9_20_ok : covM (Nat.blt 20 survO.length) (survM.getD 9 default).1 (survB.getD 20 default).1 (survM.getD 9 default).2.2
      (survB.getD 20 default).2.2 CM_9_20 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 20 default).2.2 CM_9_20 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_20, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_9_20_0
  · exact VM_9_20_1
  · exact VM_9_20_2

def EM_9_21_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_21_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 21 default).2.2
    EM_9_21_0.1 true (samePerms.contains EM_9_21_0.1) EM_9_21_0.2.1 EM_9_21_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_21_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_21_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 21 default).2.2
    EM_9_21_1.1 true (samePerms.contains EM_9_21_1.1) EM_9_21_1.2.1 EM_9_21_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_21_2 : PEnt := ([3, 2, 0, 4, 1], none,
  [.signedAdd 10 [0, 1] (some (4, 2, 3)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 14 [0, 1] (some (0, 1, 3)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 20 [0, 1] (some (0, 2, 2)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 18], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 10 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩])
theorem VM_9_21_2 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 21 default).2.2
    EM_9_21_2.1 true (samePerms.contains EM_9_21_2.1) EM_9_21_2.2.1 EM_9_21_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_21 : List PEnt := [EM_9_21_0, EM_9_21_1, EM_9_21_2]

theorem CM_9_21_ok : covM (Nat.blt 21 survO.length) (survM.getD 9 default).1 (survB.getD 21 default).1 (survM.getD 9 default).2.2
      (survB.getD 21 default).2.2 CM_9_21 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 21 default).2.2 CM_9_21 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_21, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_9_21_0
  · exact VM_9_21_1
  · exact VM_9_21_2

def EM_9_22_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_22_0 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 22 default).2.2
    EM_9_22_0.1 true (samePerms.contains EM_9_22_0.1) EM_9_22_0.2.1 EM_9_22_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_22_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_9_22_1 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 22 default).2.2
    EM_9_22_1.1 true (samePerms.contains EM_9_22_1.1) EM_9_22_1.2.1 EM_9_22_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_9_22_2 : PEnt := ([3, 2, 0, 4, 1], none,
  [.signedAdd 10 [0, 1] (some (4, 2, 3)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 13 [0, 1] (some (0, 1, 3)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 19 [0, 1] (some (0, 2, 2)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 18], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 10 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 12]]⟩⟩])
theorem VM_9_22_2 : checkPairCase (survM.getD 9 default).2.2 (survB.getD 22 default).2.2
    EM_9_22_2.1 true (samePerms.contains EM_9_22_2.1) EM_9_22_2.2.1 EM_9_22_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_9_22 : List PEnt := [EM_9_22_0, EM_9_22_1, EM_9_22_2]

theorem CM_9_22_ok : covM (Nat.blt 22 survO.length) (survM.getD 9 default).1 (survB.getD 22 default).1 (survM.getD 9 default).2.2
      (survB.getD 22 default).2.2 CM_9_22 = true ∧
    ValidM (survM.getD 9 default).2.2 (survB.getD 22 default).2.2 CM_9_22 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_9_22, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_9_22_0
  · exact VM_9_22_1
  · exact VM_9_22_2

end P20.E138
