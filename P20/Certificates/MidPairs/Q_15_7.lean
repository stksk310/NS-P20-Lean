module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_15_7_0 : PEnt := ([0, 3, 1, 2, 4], none,
  [.cycle 3 1 [8, 6]])
theorem VM_15_7_0 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 7 default).2.2
    EM_15_7_0.1 true (samePerms.contains EM_15_7_0.1) EM_15_7_0.2.1 EM_15_7_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_15_7_1 : PEnt := ([0, 3, 2, 1, 4], none,
  [.cycle 3 1 [8, 6]])
theorem VM_15_7_1 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 7 default).2.2
    EM_15_7_1.1 true (samePerms.contains EM_15_7_1.1) EM_15_7_1.2.1 EM_15_7_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_15_7_2 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 2 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (0, 3, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 5 [0, 1] (some (0, 4, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 8 [0, 1] (some (0, 2, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 1] (some (2, 0, 0)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 1] (some (4, 3, 3)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 2] (some (0, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [16]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_15_7_2 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 7 default).2.2
    EM_15_7_2.1 true (samePerms.contains EM_15_7_2.1) EM_15_7_2.2.1 EM_15_7_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_15_7_3 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [8, 6]])
theorem VM_15_7_3 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 7 default).2.2
    EM_15_7_3.1 true (samePerms.contains EM_15_7_3.1) EM_15_7_3.2.1 EM_15_7_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_15_7_4 : PEnt := ([2, 4, 0, 1, 3], none,
  [.cycle 3 1 [8, 6]])
theorem VM_15_7_4 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 7 default).2.2
    EM_15_7_4.1 true (samePerms.contains EM_15_7_4.1) EM_15_7_4.2.1 EM_15_7_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_15_7_5 : PEnt := ([2, 4, 1, 0, 3], none,
  [.signedAdd 2 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 8 [0, 1] (some (0, 2, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 17 [0, 1] (some (2, 3, 2)) 2 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 8 [0, 2] (some (0, 3, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 19 [0, 3] (some (3, 1, 2)) 1 8 ⟨⟨[1, 0], [[], [2, 18]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[1], []]⟩, ⟨(some 0), 2, 64, [[]]⟩],
    .signedEnd 12 [0, 5] (some (4, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [6, 17]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_15_7_5 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 7 default).2.2
    EM_15_7_5.1 true (samePerms.contains EM_15_7_5.1) EM_15_7_5.2.1 EM_15_7_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_15_7_6 : PEnt := ([3, 4, 1, 0, 2], none,
  [.signedAdd 2 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (0, 3, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 5 [0, 1] (some (0, 4, 0)) 3 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 8 [0, 1] (some (0, 2, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 17 [0, 1] none 3 10 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 8 [0, 2] (some (0, 3, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 3, 64, [[]]⟩],
    .signedAdd 17 [0, 2] (some (2, 1, 2)) 3 10 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [15]]⟩, ⟨(some 1), 3, 65, [[]]⟩],
    .signedEnd 20 [0, 3] none ⟨⟨[1, 0], [[], [2, 17]]⟩, ⟨[0, 1], [[2, 16], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_15_7_6 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 7 default).2.2
    EM_15_7_6.1 true (samePerms.contains EM_15_7_6.1) EM_15_7_6.2.1 EM_15_7_6.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_15_7 : List PEnt := [EM_15_7_0, EM_15_7_1, EM_15_7_2, EM_15_7_3, EM_15_7_4, EM_15_7_5, EM_15_7_6]

theorem CM_15_7_ok : covM (Nat.blt 7 survO.length) (survM.getD 15 default).1 (survB.getD 7 default).1 (survM.getD 15 default).2.2
      (survB.getD 7 default).2.2 CM_15_7 = true ∧
    ValidM (survM.getD 15 default).2.2 (survB.getD 7 default).2.2 CM_15_7 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_15_7, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_15_7_0
  · exact VM_15_7_1
  · exact VM_15_7_2
  · exact VM_15_7_3
  · exact VM_15_7_4
  · exact VM_15_7_5
  · exact VM_15_7_6

end P20.E138
