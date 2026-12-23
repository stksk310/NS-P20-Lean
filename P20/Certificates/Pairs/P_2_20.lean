module

public import P20.LastCases.PairCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def E_2_20_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 0 1 [4, 2]])
theorem V_2_20_0 : checkPairCase (survO.getD 2 default).2.2 (survO.getD 20 default).2.2
    E_2_20_0.1 false (samePerms.contains E_2_20_0.1) E_2_20_0.2.1 E_2_20_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_2_20_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 0 1 [4, 2]])
theorem V_2_20_1 : checkPairCase (survO.getD 2 default).2.2 (survO.getD 20 default).2.2
    E_2_20_1.1 false (samePerms.contains E_2_20_1.1) E_2_20_1.2.1 E_2_20_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_2_20_2 : PEnt := ([0, 4, 2, 1, 3], none,
  [.cycle 4 1 [10, 8]])
theorem V_2_20_2 : checkPairCase (survO.getD 2 default).2.2 (survO.getD 20 default).2.2
    E_2_20_2.1 false (samePerms.contains E_2_20_2.1) E_2_20_2.2.1 E_2_20_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_2_20_3 : PEnt := ([3, 4, 2, 1, 0], none,
  [.cycle 4 1 [10, 8]])
theorem V_2_20_3 : checkPairCase (survO.getD 2 default).2.2 (survO.getD 20 default).2.2
    E_2_20_3.1 false (samePerms.contains E_2_20_3.1) E_2_20_3.2.1 E_2_20_3.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_2_20_4 : PEnt := ([4, 3, 2, 1, 0], none,
  [.cycle 3 1 [12, 10]])
theorem V_2_20_4 : checkPairCase (survO.getD 2 default).2.2 (survO.getD 20 default).2.2
    E_2_20_4.1 false (samePerms.contains E_2_20_4.1) E_2_20_4.2.1 E_2_20_4.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def C_2_20 : List PEnt := [E_2_20_0, E_2_20_1, E_2_20_2, E_2_20_3, E_2_20_4]

theorem C_2_20_cov : covB (survO.getD 2 default).1 (survO.getD 20 default).1 (survO.getD 2 default).2.2 (survO.getD 20 default).2.2 C_2_20 = true := P20.Fast202.covB_fast (by decide +kernel)

theorem C_2_20_valid : ValidP (survO.getD 2 default).2.2 (survO.getD 20 default).2.2 C_2_20 := by
  intro c hc
  simp only [C_2_20, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact V_2_20_0
  · exact V_2_20_1
  · exact V_2_20_2
  · exact V_2_20_3
  · exact V_2_20_4

end P20.E138
