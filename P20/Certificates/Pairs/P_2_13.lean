module

public import P20.LastCases.PairCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def E_2_13_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 4 1 [10, 8]])
theorem V_2_13_0 : checkPairCase (survO.getD 2 default).2.2 (survO.getD 13 default).2.2
    E_2_13_0.1 false (samePerms.contains E_2_13_0.1) E_2_13_0.2.1 E_2_13_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_2_13_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 3 1 [12, 10]])
theorem V_2_13_1 : checkPairCase (survO.getD 2 default).2.2 (survO.getD 13 default).2.2
    E_2_13_1.1 false (samePerms.contains E_2_13_1.1) E_2_13_1.2.1 E_2_13_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_2_13_2 : PEnt := ([0, 4, 1, 2, 3], none,
  [.cycle 3 1 [12, 10]])
theorem V_2_13_2 : checkPairCase (survO.getD 2 default).2.2 (survO.getD 13 default).2.2
    E_2_13_2.1 false (samePerms.contains E_2_13_2.1) E_2_13_2.2.1 E_2_13_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_2_13_3 : PEnt := ([1, 3, 2, 0, 4], none,
  [.cycle 3 1 [12, 10]])
theorem V_2_13_3 : checkPairCase (survO.getD 2 default).2.2 (survO.getD 13 default).2.2
    E_2_13_3.1 false (samePerms.contains E_2_13_3.1) E_2_13_3.2.1 E_2_13_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_2_13_4 : PEnt := ([2, 4, 0, 1, 3], none,
  [.cycle 3 1 [12, 10]])
theorem V_2_13_4 : checkPairCase (survO.getD 2 default).2.2 (survO.getD 13 default).2.2
    E_2_13_4.1 false (samePerms.contains E_2_13_4.1) E_2_13_4.2.1 E_2_13_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_2_13_5 : PEnt := ([4, 2, 0, 1, 3], none,
  [.cycle 3 1 [12, 10]])
theorem V_2_13_5 : checkPairCase (survO.getD 2 default).2.2 (survO.getD 13 default).2.2
    E_2_13_5.1 false (samePerms.contains E_2_13_5.1) E_2_13_5.2.1 E_2_13_5.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def C_2_13 : List PEnt := [E_2_13_0, E_2_13_1, E_2_13_2, E_2_13_3, E_2_13_4, E_2_13_5]

theorem C_2_13_cov : covB (survO.getD 2 default).1 (survO.getD 13 default).1 (survO.getD 2 default).2.2 (survO.getD 13 default).2.2 C_2_13 = true := P20.Fast202.covB_fast (by decide +kernel)

theorem C_2_13_valid : ValidP (survO.getD 2 default).2.2 (survO.getD 13 default).2.2 C_2_13 := by
  intro c hc
  simp only [C_2_13, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact V_2_13_0
  · exact V_2_13_1
  · exact V_2_13_2
  · exact V_2_13_3
  · exact V_2_13_4
  · exact V_2_13_5

end P20.E138
