import Lean
import Blackwell

/-!
# Axiom check

Looks at every declaration in the `Blackwell` library, including private and
automatically generated ones, and fails if any of them depends on

* `sorryAx`, meaning the proof is incomplete (it uses `sorry` or `admit`), or
* any axiom outside `allowedAxioms`, which includes axioms declared in this
  project and those introduced by `native_decide`.

Run it with `bash scripts/check.sh`, which builds the project first.
-/

open Lean Elab Command

/-- The three standard axioms of Lean, used throughout Mathlib. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut incomplete : Array Name := #[]
  let mut unauthorized : Array (Name × List Name) := #[]
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless (`Blackwell).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    checked := checked + 1
    let axioms ← liftCoreM (collectAxioms name)
    if axioms.contains ``sorryAx then
      incomplete := incomplete.push name
    let bad := axioms.toList.filter fun a => a != ``sorryAx && !allowedAxioms.contains a
    unless bad.isEmpty do
      unauthorized := unauthorized.push (name, bad)
  for name in incomplete do
    logError m!"Incomplete proof: '{name}' depends on `sorry`."
  for (name, bad) in unauthorized do
    logError m!"Unauthorized axiom: '{name}' depends on {bad}."
  if checked == 0 then
    logError "No Blackwell declarations were found, so nothing was checked."
  logInfo m!"Checked {checked} declarations: {incomplete.size} incomplete, \
    {unauthorized.size} with unauthorized axioms."
