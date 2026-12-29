import Lean
import Blackwell.MainTheorem

/-!
# What the main theorem depends on

Collects every constant that occurs, directly or indirectly, in the main theorem
(`determinacyStatement`) and in its form as a derivation from ZF (`zf_derives_determinacy`), and
reports: the axioms; constants whose names suggest a choice axiom of set theory, compactness, or
measure theory; and the declarations of this project that use one of Lean's choice operators
directly.

`Ultrafilter` and `zorn` occur through the completeness theorem of the Foundation library, and hence
only in `zf_derives_determinacy`. Lean's choice operators are used by the project itself only for
objects that are uniquely determined.

Run it with `lake env lean scripts/Closure.lean` after `lake build`.
-/

open Lean

/-- The constants that occur in the type or value of `c`. -/
def usedBy (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | none => #[]
  | some i => (i.type.getUsedConstants ++ (i.value? (allowOpaque := true)).elim #[]
      Expr.getUsedConstants) ++ (match i with | .inductInfo v => v.ctors.toArray | _ => #[])

run_cmd do
  let env ← getEnv
  let mut todo : Array Name :=
    #[``Blackwell.zf_derives_determinacy, ``Blackwell.determinacyStatement]
  let mut seen : NameSet := {}
  while h : todo.size > 0 do
    let c := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    todo := todo ++ (usedBy env c).filter (!seen.contains ·)
  let all := seen.toList
  let modOf (c : Name) : Name := ((env.getModuleIdxFor? c).map
    (env.header.moduleNames[·.toNat]!)).getD .anonymous
  logInfo m!"constants: {all.length}; from this project: {(all.filter fun c =>
    (`Blackwell).isPrefixOf (modOf c)).length}"
  logInfo m!"axioms: {all.filter fun c => (env.find? c).any (· matches .axiomInfo _)}"
  let bad := ["MeasureTheory", "IsCompact", "CompactSpace", "Tychonoff", "ProbabilityTheory",
    "Ultrafilter", "zorn", "WellOrderingRel", "exists_wellOrder", "𝗔𝗖", "𝗭𝗙𝗖", "𝗭𝗖",
    "AxiomOfChoice", "SetTheory.Universe", "choiceSchema"]
  let has (s t : String) : Bool := (s.splitOn t).length > 1
  for b in bad do
    let hits := all.filter fun c => has c.toString b || has (modOf c).toString b
    logInfo m!"'{b}': {hits.length} {hits.take 12}"
  let ops := [``Classical.choice, ``Classical.choose, ``Exists.choose, ``Classical.epsilon,
    ``Nonempty.some, ``Classical.indefiniteDescription, ``Function.invFun,
    ``Classical.arbitrary, ``Function.surjInv, ``Classical.skolem, ``Classical.axiomOfChoice]
  for c in all do
    if (`Blackwell).isPrefixOf (modOf c) then
      let u := (usedBy env c).filter fun d => ops.contains d
      unless u.isEmpty do logInfo m!"{modOf c}: {c} uses {u.toList}"
