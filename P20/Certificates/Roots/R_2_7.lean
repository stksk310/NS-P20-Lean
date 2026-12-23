module

public import P20.Certificates.Index.Keys138

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P20.E138

open P20.Chk202 P20.Builder202
def R_2_7_keys : List (Option (Nat × Nat)) := [some (109702198913154, 109702198913154), some (250439687252098, 114100245416066), some (109702198896770, 109702198904962), some (114100245416066, 250439687252098), some (109702198904962, 109702198896770), some (109697904009346, 109689316106370), some (391172880195714, 127281493762178), some (109697903485058, 109689307717762), some (109689316106370, 109697904009346), some (127281493762178, 391172880195714), some (109689307717762, 109697903485058), some (109706493878402, 109706493878402), some (109689314009218, 109697903943810), some (109697903943810, 109689314009218), some (109702198911106, 109702198911106)]

theorem R_2_7_tabs : (runRoot (rootOf 2 [1, 5])).map osKey = R_2_7_keys := by decide +kernel

theorem R_2_7_hit : R_2_7_keys.all (keyHit keysL) = true := by decide +kernel

theorem R_2_7 : rootOK allG survO (rootOf 2 [1, 5]) = true :=
  rootOK_of allG_cov allG_wf allG_keys R_2_7_tabs R_2_7_hit

end P20.E138
