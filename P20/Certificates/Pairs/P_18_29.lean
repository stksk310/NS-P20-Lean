module

public import P20.LastCases.PairCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def E_18_29_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [20, 18]])
theorem V_18_29_0 : checkPairCase (survO.getD 18 default).2.2 (survO.getD 29 default).2.2
    E_18_29_0.1 false (samePerms.contains E_18_29_0.1) E_18_29_0.2.1 E_18_29_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_18_29_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [9, 7]])
theorem V_18_29_1 : checkPairCase (survO.getD 18 default).2.2 (survO.getD 29 default).2.2
    E_18_29_1.1 false (samePerms.contains E_18_29_1.1) E_18_29_1.2.1 E_18_29_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_18_29_2 : PEnt := ([3, 2, 1, 0, 4], none,
  [.cycle 4 1 [17, 15]])
theorem V_18_29_2 : checkPairCase (survO.getD 18 default).2.2 (survO.getD 29 default).2.2
    E_18_29_2.1 false (samePerms.contains E_18_29_2.1) E_18_29_2.2.1 E_18_29_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_18_29_3 : PEnt := ([4, 3, 2, 0, 1], none,
  [.cycle 1 1 [17, 15]])
theorem V_18_29_3 : checkPairCase (survO.getD 18 default).2.2 (survO.getD 29 default).2.2
    E_18_29_3.1 false (samePerms.contains E_18_29_3.1) E_18_29_3.2.1 E_18_29_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def C_18_29 : List PEnt := [E_18_29_0, E_18_29_1, E_18_29_2, E_18_29_3]

theorem C_18_29_cov : covB (survO.getD 18 default).1 (survO.getD 29 default).1 (survO.getD 18 default).2.2 (survO.getD 29 default).2.2 C_18_29 = true := P20.Fast202.covB_fast (by decide +kernel)

theorem C_18_29_valid : ValidP (survO.getD 18 default).2.2 (survO.getD 29 default).2.2 C_18_29 := by
  intro c hc
  simp only [C_18_29, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact V_18_29_0
  · exact V_18_29_1
  · exact V_18_29_2
  · exact V_18_29_3

end P20.E138
