module

public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.Clear

@[expose] public section

open Lean Meta Elab Tactic
/-- Discard irrelevant hypotheses before passing a short linear identity to omega.
    This changes only the local context and contributes no mathematical axioms. -/
elab "retain " xs:ident* : tactic => do
  let names := xs.map (·.getId)
  liftMetaTactic1 fun m => m.withContext do
    let mut ids := #[]
    for d in ← getLCtx do
      unless d.isImplementationDetail || names.contains d.userName do
        if ← isProp d.type then ids := ids.push d.fvarId
    m.tryClearMany ids

/-- Keep inequalities on exponents, together with the one negative-coordinate disjunction. -/
elab "coefficients" : tactic => do
  liftMetaTactic1 fun m => m.withContext do
    let mut ids := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail || d.userName == `neg then continue
      if ← isProp d.type then
        let ty := (← instantiateMVars d.type).consumeMData
        if ty.getAppArgs.any (fun arg => arg.consumeMData.isConstOf ``Nat) then continue
        if [``Nat.lt,``Nat.le].contains (ty.getAppFn.constName?.getD .anonymous) then continue
        ids := ids.push d.fvarId
    m.tryClearMany ids
