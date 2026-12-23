module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_11_39_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 12 [0, 1] (some (3, 0, 2)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 20 [0, 1] (some (0, 2, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 13], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 3 [0, 2] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 12 [0, 2] (some (2, 0, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 2] (some (3, 4, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 1 [0, 4] (some (3, 1, 0)) 2 2 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 65, [[]]⟩],
    .signedEnd 6 [0, 4] (some (3, 0, 2)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_39_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 39 default).2.2
    EM_11_39_0.1 true (samePerms.contains EM_11_39_0.1) EM_11_39_0.2.1 EM_11_39_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_39_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 12 [0, 1] (some (4, 2, 0)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 22 [0, 1] (some (0, 2, 2)) 2 10 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 3 [0, 2] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 12 [0, 2] (some (2, 0, 0)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 2] (some (4, 3, 3)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 12 [0, 3] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 12]]⟩⟩])
theorem VM_11_39_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 39 default).2.2
    EM_11_39_1.1 true (samePerms.contains EM_11_39_1.1) EM_11_39_1.2.1 EM_11_39_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_39 : List PEnt := [EM_11_39_0, EM_11_39_1]

theorem CM_11_39_ok : covM (Nat.blt 39 survO.length) (survM.getD 11 default).1 (survB.getD 39 default).1 (survM.getD 11 default).2.2
      (survB.getD 39 default).2.2 CM_11_39 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 39 default).2.2 CM_11_39 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_39, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_11_39_0
  · exact VM_11_39_1

def EM_11_40_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 1 1 [17, 15]])
theorem VM_11_40_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 40 default).2.2
    EM_11_40_0.1 true (samePerms.contains EM_11_40_0.1) EM_11_40_0.2.1 EM_11_40_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_40_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 1 1 [15, 13]])
theorem VM_11_40_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 40 default).2.2
    EM_11_40_1.1 true (samePerms.contains EM_11_40_1.1) EM_11_40_1.2.1 EM_11_40_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_40 : List PEnt := [EM_11_40_0, EM_11_40_1]

theorem CM_11_40_ok : covM (Nat.blt 40 survO.length) (survM.getD 11 default).1 (survB.getD 40 default).1 (survM.getD 11 default).2.2
      (survB.getD 40 default).2.2 CM_11_40 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 40 default).2.2 CM_11_40 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_40, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_11_40_0
  · exact VM_11_40_1

def EM_11_41_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 12 [0, 1] (some (3, 0, 2)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 20 [0, 1] (some (0, 2, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 13], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 3 [0, 2] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 12 [0, 2] (some (2, 0, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 2] (some (3, 4, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 1 [0, 4] (some (3, 1, 0)) 2 2 ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 65, [[]]⟩],
    .signedEnd 6 [0, 4] (some (3, 0, 2)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_41_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 41 default).2.2
    EM_11_41_0.1 true (samePerms.contains EM_11_41_0.1) EM_11_41_0.2.1 EM_11_41_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_41_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 12 [0, 1] (some (4, 2, 0)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 21 [0, 1] (some (0, 2, 2)) 2 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 15], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 3 [0, 2] (some (4, 1, 2)) 4 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 12 [0, 2] (some (2, 0, 0)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 2] (some (4, 3, 3)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 12 [0, 3] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 12]]⟩⟩])
theorem VM_11_41_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 41 default).2.2
    EM_11_41_1.1 true (samePerms.contains EM_11_41_1.1) EM_11_41_1.2.1 EM_11_41_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_41 : List PEnt := [EM_11_41_0, EM_11_41_1]

theorem CM_11_41_ok : covM (Nat.blt 41 survO.length) (survM.getD 11 default).1 (survB.getD 41 default).1 (survM.getD 11 default).2.2
      (survB.getD 41 default).2.2 CM_11_41 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 41 default).2.2 CM_11_41 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_41, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_11_41_0
  · exact VM_11_41_1

def EM_11_42_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_42_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 42 default).2.2
    EM_11_42_0.1 true (samePerms.contains EM_11_42_0.1) EM_11_42_0.2.1 EM_11_42_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_42_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_42_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 42 default).2.2
    EM_11_42_1.1 true (samePerms.contains EM_11_42_1.1) EM_11_42_1.2.1 EM_11_42_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_42 : List PEnt := [EM_11_42_0, EM_11_42_1]

theorem CM_11_42_ok : covM (Nat.blt 42 survO.length) (survM.getD 11 default).1 (survB.getD 42 default).1 (survM.getD 11 default).2.2
      (survB.getD 42 default).2.2 CM_11_42 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 42 default).2.2 CM_11_42 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_42, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_11_42_0
  · exact VM_11_42_1

def EM_11_43_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_43_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 43 default).2.2
    EM_11_43_0.1 true (samePerms.contains EM_11_43_0.1) EM_11_43_0.2.1 EM_11_43_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_43_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_43_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 43 default).2.2
    EM_11_43_1.1 true (samePerms.contains EM_11_43_1.1) EM_11_43_1.2.1 EM_11_43_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_43 : List PEnt := [EM_11_43_0, EM_11_43_1]

theorem CM_11_43_ok : covM (Nat.blt 43 survO.length) (survM.getD 11 default).1 (survB.getD 43 default).1 (survM.getD 11 default).2.2
      (survB.getD 43 default).2.2 CM_11_43 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 43 default).2.2 CM_11_43 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_43, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_11_43_0
  · exact VM_11_43_1

def EM_11_44_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_44_0 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 44 default).2.2
    EM_11_44_0.1 true (samePerms.contains EM_11_44_0.1) EM_11_44_0.2.1 EM_11_44_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_11_44_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 6], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_11_44_1 : checkPairCase (survM.getD 11 default).2.2 (survB.getD 44 default).2.2
    EM_11_44_1.1 true (samePerms.contains EM_11_44_1.1) EM_11_44_1.2.1 EM_11_44_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_11_44 : List PEnt := [EM_11_44_0, EM_11_44_1]

theorem CM_11_44_ok : covM (Nat.blt 44 survO.length) (survM.getD 11 default).1 (survB.getD 44 default).1 (survM.getD 11 default).2.2
      (survB.getD 44 default).2.2 CM_11_44 = true ∧
    ValidM (survM.getD 11 default).2.2 (survB.getD 44 default).2.2 CM_11_44 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_11_44, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact VM_11_44_0
  · exact VM_11_44_1

end P20.E138
