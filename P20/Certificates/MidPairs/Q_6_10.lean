module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_6_20_0 : PEnt := ([1, 0, 2, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 1] none 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 1] (some (3, 2, 3)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 13 [0, 1] (some (4, 2, 3)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 18 [0, 1] (some (2, 1, 2)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 22 [0, 1] (some (0, 2, 2)) 3 9 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 20], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 13 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_6_20_0 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 20 default).2.2
    EM_6_20_0.1 true (samePerms.contains EM_6_20_0.1) EM_6_20_0.2.1 EM_6_20_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_20_1 : PEnt := ([2, 0, 3, 4, 1], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_20_1 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 20 default).2.2
    EM_6_20_1.1 true (samePerms.contains EM_6_20_1.1) EM_6_20_1.2.1 EM_6_20_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_20_2 : PEnt := ([2, 1, 0, 3, 4], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 4, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_6_20_2 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 20 default).2.2
    EM_6_20_2.1 true (samePerms.contains EM_6_20_2.1) EM_6_20_2.2.1 EM_6_20_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_20_3 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 5 [0, 1] (some (3, 4, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedEnd 6 [0, 1] (some (1, 0, 2)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_6_20_3 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 20 default).2.2
    EM_6_20_3.1 true (samePerms.contains EM_6_20_3.1) EM_6_20_3.2.1 EM_6_20_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_20_4 : PEnt := ([2, 3, 0, 1, 4], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_20_4 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 20 default).2.2
    EM_6_20_4.1 true (samePerms.contains EM_6_20_4.1) EM_6_20_4.2.1 EM_6_20_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_20_5 : PEnt := ([2, 3, 0, 4, 1], none,
  [.cycle 3 1 [6, 4]])
theorem VM_6_20_5 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 20 default).2.2
    EM_6_20_5.1 true (samePerms.contains EM_6_20_5.1) EM_6_20_5.2.1 EM_6_20_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_6_20_6 : PEnt := ([3, 2, 0, 4, 1], none,
  [.signedAdd 5 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 12 [0, 1] (some (4, 2, 3)) 4 4 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], []]⟩],
    .signedAdd 15 [0, 1] (some (0, 3, 3)) 3 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 14], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 64, [[]]⟩],
    .signedAdd 16 [0, 1] (some (0, 1, 3)) 2 7 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[1], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 22 [0, 1] (some (0, 2, 2)) 3 10 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 18], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩, ⟨[0, 1], [[], []]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 12 [0, 2] (some (2, 1, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 12], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[1, 0], [[], [2, 8]]⟩⟩])
theorem VM_6_20_6 : checkPairCase (survM.getD 6 default).2.2 (survB.getD 20 default).2.2
    EM_6_20_6.1 true (samePerms.contains EM_6_20_6.1) EM_6_20_6.2.1 EM_6_20_6.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_6_20 : List PEnt := [EM_6_20_0, EM_6_20_1, EM_6_20_2, EM_6_20_3, EM_6_20_4, EM_6_20_5, EM_6_20_6]

theorem CM_6_20_ok : covM (Nat.blt 20 survO.length) (survM.getD 6 default).1 (survB.getD 20 default).1 (survM.getD 6 default).2.2
      (survB.getD 20 default).2.2 CM_6_20 = true ∧
    ValidM (survM.getD 6 default).2.2 (survB.getD 20 default).2.2 CM_6_20 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_6_20, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_6_20_0
  · exact VM_6_20_1
  · exact VM_6_20_2
  · exact VM_6_20_3
  · exact VM_6_20_4
  · exact VM_6_20_5
  · exact VM_6_20_6

end P20.E138
