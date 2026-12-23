module

public import P20.LastCases.PairCov138
public import P20.Fast.Groups
public import P20.Fast.Cover

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138
open P20.Chk202 P20.Builder202

def E_24_30_0 : PEnt := ([2, 1, 0, 3, 4], none,
  [.cycle 3 1 [6, 4]])
theorem V_24_30_0 : checkPairCase (survO.getD 24 default).2.2 (survO.getD 30 default).2.2
    E_24_30_0.1 false (samePerms.contains E_24_30_0.1) E_24_30_0.2.1 E_24_30_0.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_24_30_1 : PEnt := ([2, 1, 0, 4, 3], none,
  [.cycle 4 1 [4, 2]])
theorem V_24_30_1 : checkPairCase (survO.getD 24 default).2.2 (survO.getD 30 default).2.2
    E_24_30_1.1 false (samePerms.contains E_24_30_1.1) E_24_30_1.2.1 E_24_30_1.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def E_24_30_2 : PEnt := ([1, 4, 0, 3, 2], none,
  [.cycle 3 1 [6, 4]])
theorem V_24_30_2 : checkPairCase (survO.getD 24 default).2.2 (survO.getD 30 default).2.2
    E_24_30_2.1 false (samePerms.contains E_24_30_2.1) E_24_30_2.2.1 E_24_30_2.2.2 = true := P20.Fast202.pairF_sound (by decide +kernel)

def C_24_30 : List PEnt := [E_24_30_0, E_24_30_1, E_24_30_2]

theorem C_24_30_cov : covB (survO.getD 24 default).1 (survO.getD 30 default).1 (survO.getD 24 default).2.2 (survO.getD 30 default).2.2 C_24_30 = true := P20.Fast202.covB_fast (by decide +kernel)

theorem C_24_30_valid : ValidP (survO.getD 24 default).2.2 (survO.getD 30 default).2.2 C_24_30 := by
  intro c hc
  simp only [C_24_30, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact V_24_30_0
  · exact V_24_30_1
  · exact V_24_30_2

end P20.E138
