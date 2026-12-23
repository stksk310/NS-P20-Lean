module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_2_7_0 : PEnt := ([1, 4, 2, 3, 0], none,
  [.signedAdd 10 [0, 1] none 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 18 [0, 1] (some (0, 2, 2)) 2 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 18], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 10 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 12]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_7_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 7 default).2.2
    EM_2_7_0.1 true (samePerms.contains EM_2_7_0.1) EM_2_7_0.2.1 EM_2_7_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_7_1 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 10 [0, 1] (some (4, 3, 0)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 19 [0, 1] (some (0, 2, 2)) 2 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 17], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 19 [0, 1] (some (0, 3, 2)) 2 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 17], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 5 [0, 3] (some (3, 4, 3)) ⟨⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩⟩])
theorem VM_2_7_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 7 default).2.2
    EM_2_7_1.1 true (samePerms.contains EM_2_7_1.1) EM_2_7_1.2.1 EM_2_7_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_7_2 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 3, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_7_2 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 7 default).2.2
    EM_2_7_2.1 true (samePerms.contains EM_2_7_2.1) EM_2_7_2.2.1 EM_2_7_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_7 : List PEnt := [EM_2_7_0, EM_2_7_1, EM_2_7_2]

theorem CM_2_7_ok : covM (Nat.blt 7 survO.length) (survM.getD 2 default).1 (survB.getD 7 default).1 (survM.getD 2 default).2.2
      (survB.getD 7 default).2.2 CM_2_7 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 7 default).2.2 CM_2_7 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_7, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_2_7_0
  · exact VM_2_7_1
  · exact VM_2_7_2

def EM_2_8_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (3, 1, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_8_0 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 8 default).2.2
    EM_2_8_0.1 true (samePerms.contains EM_2_8_0.1) EM_2_8_0.2.1 EM_2_8_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_8_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (3, 2, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 5 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_8_1 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 8 default).2.2
    EM_2_8_1.1 true (samePerms.contains EM_2_8_1.1) EM_2_8_1.2.1 EM_2_8_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_2_8_2 : PEnt := ([2, 4, 0, 1, 3], none,
  [.signedAdd 14 [0, 1] (some (0, 2, 3)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 17 [0, 1] (some (0, 3, 2)) 3 8 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedEnd 17 [0, 2] (some (0, 1, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [4, 16]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_2_8_2 : checkPairCase (survM.getD 2 default).2.2 (survB.getD 8 default).2.2
    EM_2_8_2.1 true (samePerms.contains EM_2_8_2.1) EM_2_8_2.2.1 EM_2_8_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_2_8 : List PEnt := [EM_2_8_0, EM_2_8_1, EM_2_8_2]

theorem CM_2_8_ok : covM (Nat.blt 8 survO.length) (survM.getD 2 default).1 (survB.getD 8 default).1 (survM.getD 2 default).2.2
      (survB.getD 8 default).2.2 CM_2_8 = true ∧
    ValidM (survM.getD 2 default).2.2 (survB.getD 8 default).2.2 CM_2_8 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_2_8, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact VM_2_8_0
  · exact VM_2_8_1
  · exact VM_2_8_2

end P20.E138
