module

public import P20.Certificates.Index.Keys138

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138

open P20.Chk202 P20.Builder202
def R_2_6_keys : List (Option (Nat × Nat)) := []

theorem R_2_6_tabs : (runRoot (rootOf 2 [9])).map osKey = R_2_6_keys := by decide +kernel

theorem R_2_6_hit : R_2_6_keys.all (keyHit keysL) = true := by decide +kernel

theorem R_2_6 : rootOK allG survO (rootOf 2 [9]) = true :=
  rootOK_of allG_cov allG_wf allG_keys R_2_6_tabs R_2_6_hit

end P20.E138
