module

public import P20.LastCases.MNCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def EM_15_29_0 : PEnt := ([1, 2, 4, 3, 0], none,
  [.cycle 0 1 [20, 18]])
theorem VM_15_29_0 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 29 default).2.2
    EM_15_29_0.1 true (samePerms.contains EM_15_29_0.1) EM_15_29_0.2.1 EM_15_29_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_15_29_1 : PEnt := ([1, 4, 0, 3, 2], none,
  [.cycle 1 1 [20, 18]])
theorem VM_15_29_1 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 29 default).2.2
    EM_15_29_1.1 true (samePerms.contains EM_15_29_1.1) EM_15_29_1.2.1 EM_15_29_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_15_29_2 : PEnt := ([1, 4, 2, 3, 0], none,
  [.cycle 0 1 [18, 16]])
theorem VM_15_29_2 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 29 default).2.2
    EM_15_29_2.1 true (samePerms.contains EM_15_29_2.1) EM_15_29_2.2.1 EM_15_29_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_15_29_3 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [8, 6]])
theorem VM_15_29_3 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 29 default).2.2
    EM_15_29_3.1 true (samePerms.contains EM_15_29_3.1) EM_15_29_3.2.1 EM_15_29_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_15_29_4 : PEnt := ([2, 1, 0, 4, 3], none,
  [.signedAdd 2 [0, 1] (some (0, 2, 0)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 2 [0, 1] (some (3, 4, 2)) 3 3 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 5], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 8 [0, 1] (some (0, 2, 0)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedAdd 8 [0, 1] (some (3, 4, 2)) 3 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 10], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[], []⟩, ⟨[0, 1], [[], [1]]⟩⟩ [⟨none, 0, 67, [[], [1]]⟩, ⟨(some 1), 2, 66, [[]]⟩],
    .signedAdd 17 [0, 1] (some (0, 2, 0)) 4 6 ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 17], []]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [1]]⟩, ⟨[], []⟩⟩ [⟨none, 0, 66, [[], [1]]⟩, ⟨(some 1), 2, 65, [[]]⟩],
    .signedEnd 6 [0, 2] (some (0, 3, 3)) ⟨⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[2, 8], [4]]⟩, ⟨[0, 1], [[], []]⟩, ⟨[0, 1], [[], [25]]⟩, ⟨[0, 1], [[], []]⟩⟩])
theorem VM_15_29_4 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 29 default).2.2
    EM_15_29_4.1 true (samePerms.contains EM_15_29_4.1) EM_15_29_4.2.1 EM_15_29_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_15_29_5 : PEnt := ([2, 3, 1, 4, 0], none,
  [.cycle 0 1 [20, 18]])
theorem VM_15_29_5 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 29 default).2.2
    EM_15_29_5.1 true (samePerms.contains EM_15_29_5.1) EM_15_29_5.2.1 EM_15_29_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_15_29_6 : PEnt := ([2, 4, 0, 3, 1], none,
  [.cycle 1 1 [18, 16]])
theorem VM_15_29_6 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 29 default).2.2
    EM_15_29_6.1 true (samePerms.contains EM_15_29_6.1) EM_15_29_6.2.1 EM_15_29_6.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def EM_15_29_7 : PEnt := ([4, 3, 1, 2, 0], none,
  [.cycle 0 1 [18, 16]])
theorem VM_15_29_7 : checkPairCase (survM.getD 15 default).2.2 (survB.getD 29 default).2.2
    EM_15_29_7.1 true (samePerms.contains EM_15_29_7.1) EM_15_29_7.2.1 EM_15_29_7.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def CM_15_29 : List PEnt := [EM_15_29_0, EM_15_29_1, EM_15_29_2, EM_15_29_3, EM_15_29_4, EM_15_29_5, EM_15_29_6, EM_15_29_7]

theorem CM_15_29_ok : covM (Nat.blt 29 survO.length) (survM.getD 15 default).1 (survB.getD 29 default).1 (survM.getD 15 default).2.2
      (survB.getD 29 default).2.2 CM_15_29 = true ∧
    ValidM (survM.getD 15 default).2.2 (survB.getD 29 default).2.2 CM_15_29 := by
  refine ⟨P20.Fast202.covM_fast (by decide +kernel), fun c hc => ?_⟩
  simp only [CM_15_29, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact VM_15_29_0
  · exact VM_15_29_1
  · exact VM_15_29_2
  · exact VM_15_29_3
  · exact VM_15_29_4
  · exact VM_15_29_5
  · exact VM_15_29_6
  · exact VM_15_29_7

end P20.E138
