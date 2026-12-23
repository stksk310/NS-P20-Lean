module

public import P20.Certificates.Index.Keys138

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138

open P20.Chk202 P20.Builder202
def R_3_10_keys : List (Option (Nat × Nat)) := []

theorem R_3_10_tabs : (runRoot (rootOf 3 [2, 9])).map osKey = R_3_10_keys := by decide +kernel

theorem R_3_10_hit : R_3_10_keys.all (keyHit keysL) = true := by decide +kernel

theorem R_3_10 : rootOK allG survO (rootOf 3 [2, 9]) = true :=
  rootOK_of allG_cov allG_wf allG_keys R_3_10_tabs R_3_10_hit

end P20.E138
