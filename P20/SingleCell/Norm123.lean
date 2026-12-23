module

public import P20.SingleCell.Real123

@[expose] public section

/-! The 104 normalised E88 tables; every table of `genAll` is one of them up to a renaming of i, j, k. -/
namespace P20.Chk

def normTabs : List Tab := [
  [[false, true, false, false, false], [true, false, true, false, false], [true, false, false, true, false], [false, false, true, false, true], [false, true, false, true, false], [false, false, false, true, true], [false, false, true, true, false], [true, false, false, false, true], [true, true, false, false, false], [true, false, true, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [true, false, false, true, false], [false, false, true, false, true], [false, true, false, true, false], [false, false, false, true, true], [false, false, true, true, false], [true, false, false, false, true], [true, true, false, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [true, false, false, true, false], [false, false, true, false, true], [false, true, false, true, false], [false, false, false, true, true], [false, false, true, true, false], [true, false, false, false, true], [true, true, false, false, false], [true, true, true, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [true, false, false, true, false], [false, true, false, false, true], [false, false, true, true, false], [false, false, false, true, true], [false, false, true, false, true], [true, false, false, true, false], [true, true, false, false, false], [true, false, true, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [true, false, false, true, false], [false, true, false, false, true], [false, false, true, true, false], [false, false, false, true, true], [false, false, true, false, true], [true, false, false, true, false], [true, true, false, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [true, false, false, true, false], [false, true, false, false, true], [false, false, true, true, false], [false, false, false, true, true], [false, false, true, false, true], [true, false, false, true, false], [true, true, false, false, false], [true, true, true, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [true, false, false, true, true], [false, false, true, false, true], [false, true, false, true, false], [false, false, false, true, true], [false, false, true, true, false], [true, false, false, false, true], [true, true, false, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, false, false, true, true], [true, false, true, false, false], [false, true, false, true, false], [false, false, true, false, true], [false, false, true, true, false], [true, false, false, false, true], [true, true, false, false, false], [true, false, false, true, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, false, false, true, true], [true, false, true, false, false], [false, true, false, true, false], [false, false, true, false, true], [false, false, true, true, false], [true, false, false, false, true], [true, true, false, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, false, false, true, true], [true, false, true, false, false], [false, true, false, true, false], [false, false, true, false, true], [false, false, true, true, false], [true, false, false, false, true], [true, true, false, false, false], [true, true, false, true, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, false, false, true, true], [true, false, true, false, true], [false, true, false, true, false], [false, false, true, false, true], [false, false, true, true, false], [true, false, false, false, true], [true, true, false, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, false, false, true, true], [true, false, false, false, true], [false, false, true, true, false], [false, false, true, false, true], [false, false, true, true, false], [true, false, false, true, false], [true, true, false, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, false, false, true, true], [true, false, false, false, true], [false, false, true, true, false], [false, false, true, false, true], [false, false, true, true, true], [true, false, false, true, false], [true, true, false, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, false, false, true, true], [true, false, false, false, true], [false, false, true, true, false], [false, false, true, false, true], [false, false, true, false, true], [true, false, false, true, false], [true, true, false, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, false, false, true, true], [true, false, false, false, true], [false, false, true, true, false], [false, false, true, false, true], [false, false, false, true, true], [true, false, false, true, false], [true, true, false, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, false, false, true, true], [true, false, false, false, true], [false, true, true, false, false], [false, false, true, false, true], [false, false, true, true, false], [true, false, false, true, false], [true, false, false, false, true], [true, true, false, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, false, false, true, true], [true, false, false, false, true], [false, true, true, false, false], [false, false, true, false, true], [false, false, true, true, false], [true, false, false, true, false], [true, true, false, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, false, false, true, true], [true, false, false, false, true], [false, true, true, false, false], [false, false, true, false, true], [false, false, true, true, false], [true, false, false, true, false], [true, true, false, false, true], [true, true, false, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, false, false, true, true], [true, false, false, false, true], [false, true, true, true, false], [false, false, true, false, true], [false, false, true, true, false], [true, false, false, true, false], [true, true, false, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, false, false, true, true], [true, false, false, false, true], [false, true, false, true, false], [false, false, true, false, true], [false, false, true, true, false], [true, false, false, true, false], [true, true, false, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, false, false, true, true], [true, false, false, false, true], [false, true, false, true, false], [false, false, true, false, true], [false, false, true, true, false], [true, false, false, true, true], [true, true, false, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, false, false, true, true], [true, false, false, false, true], [false, true, false, true, false], [false, false, true, false, true], [false, false, true, true, false], [true, false, false, false, true], [true, true, false, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, false, false, true, true], [true, true, false, false, false], [false, false, true, true, false], [false, false, true, false, true], [false, false, true, false, true], [true, false, false, true, false], [true, true, false, false, false], [true, false, false, true, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, false, false, true, true], [true, true, false, false, false], [false, false, true, true, false], [false, false, true, false, true], [false, false, true, false, true], [true, false, false, true, false], [true, true, false, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, false, false, true, true], [true, true, false, false, false], [false, false, true, true, false], [false, false, true, false, true], [false, false, true, false, true], [true, false, false, true, false], [true, true, false, false, false], [true, true, false, true, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, false, false, true, true], [true, true, false, false, true], [false, false, true, true, false], [false, false, true, false, true], [false, false, true, false, true], [true, false, false, true, false], [true, true, false, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, false, false, true, true], [false, false, true, false, true], [false, true, false, true, false], [false, false, true, true, false], [false, false, true, true, false], [true, false, false, false, true], [true, true, false, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, false, false, true, true], [false, false, true, false, true], [false, true, false, true, false], [false, false, true, true, true], [false, false, true, true, false], [true, false, false, false, true], [true, true, false, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, false, false, true, true], [false, false, true, false, true], [false, true, false, true, false], [false, false, true, false, true], [false, false, true, true, false], [true, false, false, false, true], [true, true, false, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, false, false, true, true], [false, false, true, false, true], [false, true, false, true, false], [false, false, false, true, true], [false, false, true, true, false], [true, false, false, false, true], [true, true, false, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, true, false, true, false], [true, false, false, false, true], [false, false, true, true, false], [false, false, true, false, true], [false, false, false, true, true], [true, false, false, true, false], [true, true, false, false, false], [true, false, true, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, true, false, true, false], [true, false, false, false, true], [false, false, true, true, false], [false, false, true, false, true], [false, false, false, true, true], [true, false, false, true, false], [true, true, false, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, true, false, true, false], [true, false, false, false, true], [false, false, true, true, false], [false, false, true, false, true], [false, false, false, true, true], [true, false, false, true, false], [true, true, false, false, false], [true, true, true, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, true, false, true, false], [false, false, true, false, true], [true, false, false, true, false], [false, false, true, true, false], [false, false, false, true, true], [true, false, false, false, true], [true, true, false, false, false], [true, false, true, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, true, false, true, false], [false, false, true, false, true], [true, false, false, true, false], [false, false, true, true, false], [false, false, false, true, true], [true, false, false, false, true], [true, true, false, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, true, false, true, false], [false, false, true, false, true], [true, false, false, true, false], [false, false, true, true, false], [false, false, false, true, true], [true, false, false, false, true], [true, true, false, false, false], [true, true, true, false, false]],
  [[false, true, false, false, false], [true, false, true, false, false], [false, true, false, true, true], [true, false, false, false, true], [false, false, true, true, false], [false, false, true, false, true], [false, false, false, true, true], [true, false, false, true, false], [true, true, false, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [true, false, true, true, false], [true, false, false, false, true], [false, false, true, false, true], [false, true, false, true, false], [false, false, false, true, true], [false, false, true, true, false], [true, false, false, false, true], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [true, false, true, true, false], [true, false, false, false, true], [false, true, false, false, true], [false, false, true, true, false], [false, false, false, true, true], [false, false, true, false, true], [true, false, false, true, false], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [true, false, true, true, false], [false, false, false, true, true], [false, false, true, false, true], [true, true, false, false, false], [false, false, true, true, false], [false, false, true, true, false], [true, false, false, false, true], [true, false, false, false, true], [true, true, false, false, false]],
  [[false, true, false, false, false], [true, false, true, true, false], [false, false, false, true, true], [false, true, false, false, true], [true, false, true, false, false], [false, false, true, true, false], [false, false, true, false, true], [true, false, false, true, false], [true, false, false, false, true], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, true, false], [true, false, false, false, true], [false, true, true, false, false], [false, true, false, false, true], [false, false, true, true, false], [true, false, false, true, false], [true, false, false, false, true], [true, false, true, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, true, false], [true, false, false, false, true], [false, true, true, false, false], [false, true, false, false, true], [false, false, true, true, false], [true, false, false, true, false], [true, false, false, false, true], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, true, false], [true, false, false, false, true], [false, true, true, false, false], [false, true, false, false, true], [false, false, true, true, false], [true, false, false, true, false], [true, false, false, false, true], [true, true, true, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, true, false], [false, false, true, false, true], [true, true, false, false, false], [false, true, false, true, false], [false, false, true, true, false], [true, false, false, false, true], [true, false, false, false, true], [true, false, true, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, true, false], [false, false, true, false, true], [true, true, false, false, false], [false, true, false, true, false], [false, false, true, true, false], [true, false, false, false, true], [true, false, false, false, true], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, true, false], [false, false, true, false, true], [true, true, false, false, false], [false, true, false, true, false], [false, false, true, true, false], [true, false, false, false, true], [true, false, false, false, true], [true, true, true, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, true, false], [false, true, false, false, true], [true, false, true, false, false], [false, true, false, true, false], [false, false, true, false, true], [true, false, false, true, false], [true, false, false, false, true], [true, false, true, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, true, false], [false, true, false, false, true], [true, false, true, false, false], [false, true, false, true, false], [false, false, true, false, true], [true, false, false, true, false], [true, false, false, false, true], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, true, false], [false, true, false, false, true], [true, false, true, false, false], [false, true, false, true, false], [false, false, true, false, true], [true, false, false, true, false], [true, false, false, false, true], [true, true, true, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, true, true], [true, false, false, false, true], [false, true, true, false, false], [false, true, false, false, true], [false, false, true, true, false], [true, false, false, true, false], [true, false, false, false, true], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, true, true], [false, false, true, false, true], [true, true, false, false, false], [false, true, false, true, false], [false, false, true, true, false], [true, false, false, false, true], [true, false, false, false, true], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, true, true], [false, true, false, false, true], [true, false, true, false, false], [false, true, false, true, false], [false, false, true, false, true], [true, false, false, true, false], [true, false, false, false, true], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [true, false, false, false, true], [false, false, true, true, false], [false, true, false, false, true], [false, false, true, true, false], [true, false, false, true, false], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [true, false, false, false, true], [false, false, true, true, false], [false, true, false, false, true], [false, false, true, true, true], [true, false, false, true, false], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [true, false, false, false, true], [false, false, true, true, false], [false, true, false, false, true], [false, false, true, false, true], [true, false, false, true, false], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [true, false, false, false, true], [false, true, true, false, false], [false, true, false, false, true], [false, false, true, true, false], [true, false, false, true, false], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [true, false, false, false, true], [false, true, true, false, false], [false, true, false, false, true], [false, false, true, true, false], [true, false, false, true, false], [true, false, true, false, true], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [true, false, false, false, true], [false, true, true, false, false], [false, true, false, false, true], [false, false, true, true, false], [true, false, false, true, false], [true, false, false, false, true], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [true, false, false, false, true], [false, true, true, true, false], [false, true, false, false, true], [false, false, true, true, false], [true, false, false, true, false], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [true, true, false, false, false], [false, false, true, true, false], [false, true, false, false, true], [false, false, true, false, true], [true, false, false, true, false], [true, false, true, false, false], [true, false, false, true, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [true, true, false, false, false], [false, false, true, true, false], [false, true, false, false, true], [false, false, true, false, true], [true, false, false, true, false], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [true, true, false, false, false], [false, false, true, true, false], [false, true, false, false, true], [false, false, true, false, true], [true, false, false, true, false], [true, false, true, false, false], [true, true, false, true, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [true, true, false, false, true], [false, false, true, true, false], [false, true, false, false, true], [false, false, true, false, true], [true, false, false, true, false], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [false, false, true, false, true], [true, false, false, true, false], [false, true, false, true, false], [false, false, true, true, false], [true, false, false, false, true], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [false, false, true, false, true], [true, false, false, true, false], [false, true, false, true, false], [false, false, true, true, true], [true, false, false, false, true], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [false, false, true, false, true], [true, false, false, true, false], [false, true, false, true, false], [false, false, true, false, true], [true, false, false, false, true], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [false, false, true, false, true], [true, false, false, true, false], [false, true, false, true, false], [false, false, false, true, true], [true, false, false, false, true], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [false, false, true, false, true], [true, true, false, false, false], [false, true, false, true, false], [false, false, true, true, false], [true, false, false, false, true], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [false, false, true, false, true], [true, true, false, false, false], [false, true, false, true, false], [false, false, true, true, false], [true, false, false, false, true], [true, false, true, false, true], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [false, false, true, false, true], [true, true, false, false, false], [false, true, false, true, false], [false, false, true, true, false], [true, false, false, false, true], [true, false, false, false, true], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [false, false, true, false, true], [true, true, false, true, false], [false, true, false, true, false], [false, false, true, true, false], [true, false, false, false, true], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [false, false, true, false, true], [false, true, false, true, false], [false, false, false, true, true], [false, false, true, true, false], [true, false, false, false, true], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [false, false, true, false, true], [false, true, false, true, false], [false, true, false, true, false], [false, false, true, true, false], [true, false, false, false, true], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [false, false, true, false, true], [false, true, false, true, false], [false, true, false, true, true], [false, false, true, true, false], [true, false, false, false, true], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [false, false, true, false, true], [false, true, false, true, false], [false, true, false, false, true], [false, false, true, true, false], [true, false, false, false, true], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [false, true, true, false, false], [true, false, false, true, false], [false, true, false, true, false], [false, false, true, false, true], [true, false, false, false, true], [true, false, true, false, false], [true, false, false, true, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [false, true, true, false, false], [true, false, false, true, false], [false, true, false, true, false], [false, false, true, false, true], [true, false, false, false, true], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [false, true, true, false, false], [true, false, false, true, false], [false, true, false, true, false], [false, false, true, false, true], [true, false, false, false, true], [true, false, true, false, false], [true, true, false, true, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [false, true, true, false, true], [true, false, false, true, false], [false, true, false, true, false], [false, false, true, false, true], [true, false, false, false, true], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [false, true, false, false, true], [true, false, true, false, false], [false, true, false, true, false], [false, false, true, false, true], [true, false, false, true, false], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [false, true, false, false, true], [true, false, true, false, false], [false, true, false, true, false], [false, false, true, false, true], [true, false, false, true, false], [true, false, true, false, true], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [false, true, false, false, true], [true, false, true, false, false], [false, true, false, true, false], [false, false, true, false, true], [true, false, false, true, false], [true, false, false, false, true], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [false, true, false, false, true], [true, false, true, true, false], [false, true, false, true, false], [false, false, true, false, true], [true, false, false, true, false], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [false, true, false, false, true], [true, false, false, true, false], [false, true, false, true, false], [false, false, true, false, true], [true, false, false, true, false], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [false, true, false, false, true], [true, false, false, true, false], [false, true, false, true, false], [false, false, true, false, true], [true, false, false, true, true], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [false, true, false, false, true], [true, false, false, true, false], [false, true, false, true, false], [false, false, true, false, true], [true, false, false, false, true], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [false, true, false, false, true], [false, false, true, true, false], [false, false, false, true, true], [false, false, true, false, true], [true, false, false, true, false], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [false, true, false, false, true], [false, false, true, true, false], [false, true, false, true, false], [false, false, true, false, true], [true, false, false, true, false], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [false, true, false, false, true], [false, false, true, true, false], [false, true, false, true, true], [false, false, true, false, true], [true, false, false, true, false], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, false, false, false, true], [false, true, false, false, true], [false, false, true, true, false], [false, true, false, false, true], [false, false, true, false, true], [true, false, false, true, false], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, true, false, false, false], [false, false, true, false, true], [true, false, false, true, false], [false, true, false, true, false], [false, false, false, true, true], [true, false, false, false, true], [true, false, true, false, false], [true, false, true, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, true, false, false, false], [false, false, true, false, true], [true, false, false, true, false], [false, true, false, true, false], [false, false, false, true, true], [true, false, false, false, true], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, true, false, false, false], [false, false, true, false, true], [true, false, false, true, false], [false, true, false, true, false], [false, false, false, true, true], [true, false, false, false, true], [true, false, true, false, false], [true, true, true, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [true, true, false, false, true], [false, false, true, false, true], [true, false, false, true, false], [false, true, false, true, false], [false, false, false, true, true], [true, false, false, false, true], [true, false, true, false, false], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [false, false, false, true, true], [false, false, true, false, true], [true, true, false, false, false], [false, false, true, true, false], [false, false, true, true, false], [true, false, false, false, true], [true, false, false, false, true], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [false, false, false, true, true], [false, false, true, false, true], [true, true, false, false, false], [false, true, true, false, false], [false, false, true, true, false], [true, false, false, false, true], [true, false, false, false, true], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [false, false, false, true, true], [false, false, true, false, true], [true, true, false, false, false], [false, true, true, true, false], [false, false, true, true, false], [true, false, false, false, true], [true, false, false, false, true], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [false, false, false, true, true], [false, true, false, false, true], [true, false, true, false, false], [false, false, true, true, false], [false, false, true, false, true], [true, false, false, true, false], [true, false, false, false, true], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [false, false, false, true, true], [false, true, false, false, true], [true, false, true, false, false], [false, true, true, false, false], [false, false, true, false, true], [true, false, false, true, false], [true, false, false, false, true], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [false, false, false, true, true], [false, true, false, false, true], [true, false, true, false, false], [false, true, true, true, false], [false, false, true, false, true], [true, false, false, true, false], [true, false, false, false, true], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, false], [false, false, false, true, true], [false, true, false, false, true], [true, false, true, false, false], [false, true, false, true, false], [false, false, true, false, true], [true, false, false, true, false], [true, false, false, false, true], [true, true, false, false, false]],
  [[false, true, false, false, false], [false, false, true, true, true], [true, false, false, true, false], [true, false, false, false, true], [false, true, true, false, false], [false, true, false, false, true], [false, false, true, true, false], [true, false, false, true, false], [true, false, false, false, true], [true, false, true, false, false]],
  [[false, true, false, false, false], [false, false, true, true, true], [true, false, false, true, false], [false, false, true, false, true], [true, true, false, false, false], [false, true, false, true, false], [false, false, true, true, false], [true, false, false, false, true], [true, false, false, false, true], [true, false, true, false, false]]]

def perms : List (List Nat) :=
  [[0, 1, 2, 3, 4], [0, 1, 2, 4, 3], [0, 1, 3, 2, 4], [0, 1, 3, 4, 2], [0, 1, 4, 2, 3], [0, 1, 4, 3, 2]]

def permRow (π : List Nat) (r : Row) : Row := π.map fun c => bget r c

def permTab (π : List Nat) (T : Tab) : Tab :=
  [false, true].flatMap fun s => π.map fun t => permRow π (T.getD ((if s then 5 else 0) + t) [])

def goodTab (T : Tab) : Bool := perms.any fun π => normTabs.contains (permTab π T)

/-- The part of `genAll` with rows 1 and 2 fixed. -/
def sub (r1 r2 : Row) : List Tab :=
  (cand 3).flatMap fun r3 => (cand 4).flatMap fun r4 =>
  let P := [[false, true, false, false, false], r1, r2, r3, r4]
  (candQ 0 P).flatMap fun q0 => (candQ 1 P).flatMap fun q1 =>
  (candQ 2 P).flatMap fun q2 => (candQ 3 P).flatMap fun q3 =>
  (candQ 4 P).map fun q4 => [[false, true, false, false, false], r1, r2, r3, r4, q0, q1, q2, q3, q4]

theorem cand0_eq : cand 0 = [[false, true, false, false, false]] := by decide


theorem cand1_eq : cand 1 = [[false, false, false, true, true], [false, false, true, false, true], [false, false, true, true, false], [false, false, true, true, true], [true, false, false, false, true], [true, false, false, true, false], [true, false, false, true, true], [true, false, true, false, false], [true, false, true, false, true], [true, false, true, true, false], [true, false, true, true, true]] := by decide

theorem cand2_eq : cand 2 = [[false, false, false, true, true], [false, true, false, false, true], [false, true, false, true, false], [false, true, false, true, true], [true, false, false, false, true], [true, false, false, true, false], [true, false, false, true, true], [true, true, false, false, false], [true, true, false, false, true], [true, true, false, true, false], [true, true, false, true, true]] := by decide

theorem sub_0_0 : (sub [false, false, false, true, true] [false, false, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_0_1 : (sub [false, false, false, true, true] [false, true, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_0_2 : (sub [false, false, false, true, true] [false, true, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_0_3 : (sub [false, false, false, true, true] [false, true, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_0_4 : (sub [false, false, false, true, true] [true, false, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_0_5 : (sub [false, false, false, true, true] [true, false, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_0_6 : (sub [false, false, false, true, true] [true, false, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_0_7 : (sub [false, false, false, true, true] [true, true, false, false, false]).all goodTab = true := by decide +kernel
theorem sub_0_8 : (sub [false, false, false, true, true] [true, true, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_0_9 : (sub [false, false, false, true, true] [true, true, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_0_10 : (sub [false, false, false, true, true] [true, true, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_1_0 : (sub [false, false, true, false, true] [false, false, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_1_1 : (sub [false, false, true, false, true] [false, true, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_1_2 : (sub [false, false, true, false, true] [false, true, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_1_3 : (sub [false, false, true, false, true] [false, true, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_1_4 : (sub [false, false, true, false, true] [true, false, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_1_5 : (sub [false, false, true, false, true] [true, false, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_1_6 : (sub [false, false, true, false, true] [true, false, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_1_7 : (sub [false, false, true, false, true] [true, true, false, false, false]).all goodTab = true := by decide +kernel
theorem sub_1_8 : (sub [false, false, true, false, true] [true, true, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_1_9 : (sub [false, false, true, false, true] [true, true, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_1_10 : (sub [false, false, true, false, true] [true, true, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_2_0 : (sub [false, false, true, true, false] [false, false, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_2_1 : (sub [false, false, true, true, false] [false, true, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_2_2 : (sub [false, false, true, true, false] [false, true, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_2_3 : (sub [false, false, true, true, false] [false, true, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_2_4 : (sub [false, false, true, true, false] [true, false, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_2_5 : (sub [false, false, true, true, false] [true, false, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_2_6 : (sub [false, false, true, true, false] [true, false, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_2_7 : (sub [false, false, true, true, false] [true, true, false, false, false]).all goodTab = true := by decide +kernel
theorem sub_2_8 : (sub [false, false, true, true, false] [true, true, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_2_9 : (sub [false, false, true, true, false] [true, true, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_2_10 : (sub [false, false, true, true, false] [true, true, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_3_0 : (sub [false, false, true, true, true] [false, false, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_3_1 : (sub [false, false, true, true, true] [false, true, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_3_2 : (sub [false, false, true, true, true] [false, true, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_3_3 : (sub [false, false, true, true, true] [false, true, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_3_4 : (sub [false, false, true, true, true] [true, false, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_3_5 : (sub [false, false, true, true, true] [true, false, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_3_6 : (sub [false, false, true, true, true] [true, false, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_3_7 : (sub [false, false, true, true, true] [true, true, false, false, false]).all goodTab = true := by decide +kernel
theorem sub_3_8 : (sub [false, false, true, true, true] [true, true, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_3_9 : (sub [false, false, true, true, true] [true, true, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_3_10 : (sub [false, false, true, true, true] [true, true, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_4_0 : (sub [true, false, false, false, true] [false, false, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_4_1 : (sub [true, false, false, false, true] [false, true, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_4_2 : (sub [true, false, false, false, true] [false, true, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_4_3 : (sub [true, false, false, false, true] [false, true, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_4_4 : (sub [true, false, false, false, true] [true, false, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_4_5 : (sub [true, false, false, false, true] [true, false, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_4_6 : (sub [true, false, false, false, true] [true, false, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_4_7 : (sub [true, false, false, false, true] [true, true, false, false, false]).all goodTab = true := by decide +kernel
theorem sub_4_8 : (sub [true, false, false, false, true] [true, true, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_4_9 : (sub [true, false, false, false, true] [true, true, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_4_10 : (sub [true, false, false, false, true] [true, true, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_5_0 : (sub [true, false, false, true, false] [false, false, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_5_1 : (sub [true, false, false, true, false] [false, true, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_5_2 : (sub [true, false, false, true, false] [false, true, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_5_3 : (sub [true, false, false, true, false] [false, true, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_5_4 : (sub [true, false, false, true, false] [true, false, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_5_5 : (sub [true, false, false, true, false] [true, false, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_5_6 : (sub [true, false, false, true, false] [true, false, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_5_7 : (sub [true, false, false, true, false] [true, true, false, false, false]).all goodTab = true := by decide +kernel
theorem sub_5_8 : (sub [true, false, false, true, false] [true, true, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_5_9 : (sub [true, false, false, true, false] [true, true, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_5_10 : (sub [true, false, false, true, false] [true, true, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_6_0 : (sub [true, false, false, true, true] [false, false, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_6_1 : (sub [true, false, false, true, true] [false, true, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_6_2 : (sub [true, false, false, true, true] [false, true, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_6_3 : (sub [true, false, false, true, true] [false, true, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_6_4 : (sub [true, false, false, true, true] [true, false, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_6_5 : (sub [true, false, false, true, true] [true, false, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_6_6 : (sub [true, false, false, true, true] [true, false, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_6_7 : (sub [true, false, false, true, true] [true, true, false, false, false]).all goodTab = true := by decide +kernel
theorem sub_6_8 : (sub [true, false, false, true, true] [true, true, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_6_9 : (sub [true, false, false, true, true] [true, true, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_6_10 : (sub [true, false, false, true, true] [true, true, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_7_0 : (sub [true, false, true, false, false] [false, false, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_7_1 : (sub [true, false, true, false, false] [false, true, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_7_2 : (sub [true, false, true, false, false] [false, true, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_7_3 : (sub [true, false, true, false, false] [false, true, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_7_4 : (sub [true, false, true, false, false] [true, false, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_7_5 : (sub [true, false, true, false, false] [true, false, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_7_6 : (sub [true, false, true, false, false] [true, false, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_7_7 : (sub [true, false, true, false, false] [true, true, false, false, false]).all goodTab = true := by decide +kernel
theorem sub_7_8 : (sub [true, false, true, false, false] [true, true, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_7_9 : (sub [true, false, true, false, false] [true, true, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_7_10 : (sub [true, false, true, false, false] [true, true, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_8_0 : (sub [true, false, true, false, true] [false, false, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_8_1 : (sub [true, false, true, false, true] [false, true, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_8_2 : (sub [true, false, true, false, true] [false, true, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_8_3 : (sub [true, false, true, false, true] [false, true, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_8_4 : (sub [true, false, true, false, true] [true, false, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_8_5 : (sub [true, false, true, false, true] [true, false, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_8_6 : (sub [true, false, true, false, true] [true, false, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_8_7 : (sub [true, false, true, false, true] [true, true, false, false, false]).all goodTab = true := by decide +kernel
theorem sub_8_8 : (sub [true, false, true, false, true] [true, true, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_8_9 : (sub [true, false, true, false, true] [true, true, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_8_10 : (sub [true, false, true, false, true] [true, true, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_9_0 : (sub [true, false, true, true, false] [false, false, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_9_1 : (sub [true, false, true, true, false] [false, true, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_9_2 : (sub [true, false, true, true, false] [false, true, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_9_3 : (sub [true, false, true, true, false] [false, true, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_9_4 : (sub [true, false, true, true, false] [true, false, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_9_5 : (sub [true, false, true, true, false] [true, false, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_9_6 : (sub [true, false, true, true, false] [true, false, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_9_7 : (sub [true, false, true, true, false] [true, true, false, false, false]).all goodTab = true := by decide +kernel
theorem sub_9_8 : (sub [true, false, true, true, false] [true, true, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_9_9 : (sub [true, false, true, true, false] [true, true, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_9_10 : (sub [true, false, true, true, false] [true, true, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_10_0 : (sub [true, false, true, true, true] [false, false, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_10_1 : (sub [true, false, true, true, true] [false, true, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_10_2 : (sub [true, false, true, true, true] [false, true, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_10_3 : (sub [true, false, true, true, true] [false, true, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_10_4 : (sub [true, false, true, true, true] [true, false, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_10_5 : (sub [true, false, true, true, true] [true, false, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_10_6 : (sub [true, false, true, true, true] [true, false, false, true, true]).all goodTab = true := by decide +kernel
theorem sub_10_7 : (sub [true, false, true, true, true] [true, true, false, false, false]).all goodTab = true := by decide +kernel
theorem sub_10_8 : (sub [true, false, true, true, true] [true, true, false, false, true]).all goodTab = true := by decide +kernel
theorem sub_10_9 : (sub [true, false, true, true, true] [true, true, false, true, false]).all goodTab = true := by decide +kernel
theorem sub_10_10 : (sub [true, false, true, true, true] [true, true, false, true, true]).all goodTab = true := by decide +kernel

theorem genAll_sub (T : Tab) (h : T ∈ genAll) : ∃ r1 ∈ cand 1, ∃ r2 ∈ cand 2, T ∈ sub r1 r2 := by
  unfold genAll at h
  rw [cand0_eq] at h
  simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.mem_nil_iff, or_false] at h
  obtain ⟨r0, rfl, r1, h1, r2, h2, r3, h3, r4, h4, q0, g0, q1, g1, q2, g2, q3, g3, q4, g4, rfl⟩ := h
  refine ⟨r1, h1, r2, h2, ?_⟩
  unfold sub
  simp only [List.mem_flatMap, List.mem_map]
  exact ⟨r3, h3, r4, h4, q0, g0, q1, g1, q2, g2, q3, g3, q4, g4, rfl⟩


theorem genAll_good (T : Tab) (h : T ∈ genAll) : goodTab T = true := by
  obtain ⟨r1, h1, r2, h2, hs⟩ := genAll_sub T h
  rw [cand1_eq] at h1; rw [cand2_eq] at h2
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h1 h2
  rcases h1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases h2 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact List.all_eq_true.mp sub_0_0 T hs
  · exact List.all_eq_true.mp sub_0_1 T hs
  · exact List.all_eq_true.mp sub_0_2 T hs
  · exact List.all_eq_true.mp sub_0_3 T hs
  · exact List.all_eq_true.mp sub_0_4 T hs
  · exact List.all_eq_true.mp sub_0_5 T hs
  · exact List.all_eq_true.mp sub_0_6 T hs
  · exact List.all_eq_true.mp sub_0_7 T hs
  · exact List.all_eq_true.mp sub_0_8 T hs
  · exact List.all_eq_true.mp sub_0_9 T hs
  · exact List.all_eq_true.mp sub_0_10 T hs
  · exact List.all_eq_true.mp sub_1_0 T hs
  · exact List.all_eq_true.mp sub_1_1 T hs
  · exact List.all_eq_true.mp sub_1_2 T hs
  · exact List.all_eq_true.mp sub_1_3 T hs
  · exact List.all_eq_true.mp sub_1_4 T hs
  · exact List.all_eq_true.mp sub_1_5 T hs
  · exact List.all_eq_true.mp sub_1_6 T hs
  · exact List.all_eq_true.mp sub_1_7 T hs
  · exact List.all_eq_true.mp sub_1_8 T hs
  · exact List.all_eq_true.mp sub_1_9 T hs
  · exact List.all_eq_true.mp sub_1_10 T hs
  · exact List.all_eq_true.mp sub_2_0 T hs
  · exact List.all_eq_true.mp sub_2_1 T hs
  · exact List.all_eq_true.mp sub_2_2 T hs
  · exact List.all_eq_true.mp sub_2_3 T hs
  · exact List.all_eq_true.mp sub_2_4 T hs
  · exact List.all_eq_true.mp sub_2_5 T hs
  · exact List.all_eq_true.mp sub_2_6 T hs
  · exact List.all_eq_true.mp sub_2_7 T hs
  · exact List.all_eq_true.mp sub_2_8 T hs
  · exact List.all_eq_true.mp sub_2_9 T hs
  · exact List.all_eq_true.mp sub_2_10 T hs
  · exact List.all_eq_true.mp sub_3_0 T hs
  · exact List.all_eq_true.mp sub_3_1 T hs
  · exact List.all_eq_true.mp sub_3_2 T hs
  · exact List.all_eq_true.mp sub_3_3 T hs
  · exact List.all_eq_true.mp sub_3_4 T hs
  · exact List.all_eq_true.mp sub_3_5 T hs
  · exact List.all_eq_true.mp sub_3_6 T hs
  · exact List.all_eq_true.mp sub_3_7 T hs
  · exact List.all_eq_true.mp sub_3_8 T hs
  · exact List.all_eq_true.mp sub_3_9 T hs
  · exact List.all_eq_true.mp sub_3_10 T hs
  · exact List.all_eq_true.mp sub_4_0 T hs
  · exact List.all_eq_true.mp sub_4_1 T hs
  · exact List.all_eq_true.mp sub_4_2 T hs
  · exact List.all_eq_true.mp sub_4_3 T hs
  · exact List.all_eq_true.mp sub_4_4 T hs
  · exact List.all_eq_true.mp sub_4_5 T hs
  · exact List.all_eq_true.mp sub_4_6 T hs
  · exact List.all_eq_true.mp sub_4_7 T hs
  · exact List.all_eq_true.mp sub_4_8 T hs
  · exact List.all_eq_true.mp sub_4_9 T hs
  · exact List.all_eq_true.mp sub_4_10 T hs
  · exact List.all_eq_true.mp sub_5_0 T hs
  · exact List.all_eq_true.mp sub_5_1 T hs
  · exact List.all_eq_true.mp sub_5_2 T hs
  · exact List.all_eq_true.mp sub_5_3 T hs
  · exact List.all_eq_true.mp sub_5_4 T hs
  · exact List.all_eq_true.mp sub_5_5 T hs
  · exact List.all_eq_true.mp sub_5_6 T hs
  · exact List.all_eq_true.mp sub_5_7 T hs
  · exact List.all_eq_true.mp sub_5_8 T hs
  · exact List.all_eq_true.mp sub_5_9 T hs
  · exact List.all_eq_true.mp sub_5_10 T hs
  · exact List.all_eq_true.mp sub_6_0 T hs
  · exact List.all_eq_true.mp sub_6_1 T hs
  · exact List.all_eq_true.mp sub_6_2 T hs
  · exact List.all_eq_true.mp sub_6_3 T hs
  · exact List.all_eq_true.mp sub_6_4 T hs
  · exact List.all_eq_true.mp sub_6_5 T hs
  · exact List.all_eq_true.mp sub_6_6 T hs
  · exact List.all_eq_true.mp sub_6_7 T hs
  · exact List.all_eq_true.mp sub_6_8 T hs
  · exact List.all_eq_true.mp sub_6_9 T hs
  · exact List.all_eq_true.mp sub_6_10 T hs
  · exact List.all_eq_true.mp sub_7_0 T hs
  · exact List.all_eq_true.mp sub_7_1 T hs
  · exact List.all_eq_true.mp sub_7_2 T hs
  · exact List.all_eq_true.mp sub_7_3 T hs
  · exact List.all_eq_true.mp sub_7_4 T hs
  · exact List.all_eq_true.mp sub_7_5 T hs
  · exact List.all_eq_true.mp sub_7_6 T hs
  · exact List.all_eq_true.mp sub_7_7 T hs
  · exact List.all_eq_true.mp sub_7_8 T hs
  · exact List.all_eq_true.mp sub_7_9 T hs
  · exact List.all_eq_true.mp sub_7_10 T hs
  · exact List.all_eq_true.mp sub_8_0 T hs
  · exact List.all_eq_true.mp sub_8_1 T hs
  · exact List.all_eq_true.mp sub_8_2 T hs
  · exact List.all_eq_true.mp sub_8_3 T hs
  · exact List.all_eq_true.mp sub_8_4 T hs
  · exact List.all_eq_true.mp sub_8_5 T hs
  · exact List.all_eq_true.mp sub_8_6 T hs
  · exact List.all_eq_true.mp sub_8_7 T hs
  · exact List.all_eq_true.mp sub_8_8 T hs
  · exact List.all_eq_true.mp sub_8_9 T hs
  · exact List.all_eq_true.mp sub_8_10 T hs
  · exact List.all_eq_true.mp sub_9_0 T hs
  · exact List.all_eq_true.mp sub_9_1 T hs
  · exact List.all_eq_true.mp sub_9_2 T hs
  · exact List.all_eq_true.mp sub_9_3 T hs
  · exact List.all_eq_true.mp sub_9_4 T hs
  · exact List.all_eq_true.mp sub_9_5 T hs
  · exact List.all_eq_true.mp sub_9_6 T hs
  · exact List.all_eq_true.mp sub_9_7 T hs
  · exact List.all_eq_true.mp sub_9_8 T hs
  · exact List.all_eq_true.mp sub_9_9 T hs
  · exact List.all_eq_true.mp sub_9_10 T hs
  · exact List.all_eq_true.mp sub_10_0 T hs
  · exact List.all_eq_true.mp sub_10_1 T hs
  · exact List.all_eq_true.mp sub_10_2 T hs
  · exact List.all_eq_true.mp sub_10_3 T hs
  · exact List.all_eq_true.mp sub_10_4 T hs
  · exact List.all_eq_true.mp sub_10_5 T hs
  · exact List.all_eq_true.mp sub_10_6 T hs
  · exact List.all_eq_true.mp sub_10_7 T hs
  · exact List.all_eq_true.mp sub_10_8 T hs
  · exact List.all_eq_true.mp sub_10_9 T hs
  · exact List.all_eq_true.mp sub_10_10 T hs

theorem normLe3 : normTabs.all (fun T => T.all (fun r => decide (cntT r ≤ 3))) = true := by
  decide +kernel

end P20.Chk