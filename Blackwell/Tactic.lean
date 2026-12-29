import Lean

/-!
# The tactic `internal`

Goals of the form `Internal V fun x => e` are proved by recursion on the expression `e`. Each lemma
tagged `@[internal]` has a conclusion `Internal V fun x => e` and is used for goals whose expression
has the same head symbol. The tactic only applies lemmas; every proof it finds is checked by Lean.
-/

open Lean Meta Elab Tactic

namespace Blackwell

/-- The head symbol of the body of `fun x => e`. -/
def bodyHead (e : Expr) : Option Name :=
  match e.consumeMData with
  | .lam _ _ b _ => go b
  | _ => none
where go (b : Expr) : Option Name :=
  match b.consumeMData with
  | .forallE .. => some `forall
  | b => match b.getAppFn.consumeMData with
    | .const n _ => some n
    | _ => none

initialize internalExt : SimpleScopedEnvExtension (Name × Name) (NameMap (Array Name)) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun m (k, n) => m.insert k ((m.find? k).getD #[] |>.push n)
    initial := {} }

initialize registerBuiltinAttribute {
  name := `internal
  descr := "closure property used by the tactic `internal`"
  add := fun decl _ kind => do
    let info ← getConstInfo decl
    let key ← MetaM.run' do
      forallTelescopeReducing info.type fun _ concl => do
        let some f := concl.getAppArgs.back? | throwError "not a statement about `Internal`"
        let f ← if f.consumeMData.isLambda then pure f else etaExpand f
        let some k := bodyHead f | throwError "no head symbol"
        return k
    internalExt.add (key, decl) kind }

/-- One step on a goal `Internal V fun x => e`. -/
partial def internalStep (g : MVarId) : MetaM (Option (List MVarId)) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let t := t.consumeMData
  unless t.isAppOf `Blackwell.Internal do return none
  let some f := t.getAppArgs.back? | return none
  let f ← if f.consumeMData.isLambda then pure f.consumeMData else etaExpand f
  let .lam _ _ b _ := f | return none
  let b := b.consumeMData.headBeta
  let try? (n : Name) : MetaM (Option (List MVarId)) := do
    let s ← saveState
    try
      let gs ← withReducible <| g.apply (← mkConstWithFreshMVarLevels n)
        { newGoals := .nonDependentOnly }
      return some gs
    catch _ => s.restore; return none
  if !b.hasLooseBVars then return ← try? `Blackwell.Internal.const
  if b.isBVar then return ← try? `Blackwell.Internal.id
  -- a hypothesis about the goal itself
  let s ← saveState
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let dt := (← instantiateMVars d.type).consumeMData
    if dt.isAppOf `Blackwell.Internal then
      if ← withReducible <| isDefEq (← g.getType) dt then
        g.assign d.toExpr; return some []
      s.restore
  match b.getAppFn.consumeMData with
  | .fvar x =>
    -- a hypothesis about the function `x`, applied to one or more arguments
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let dt := (← instantiateMVars d.type).consumeMData
      if dt.isAppOf `Blackwell.Internal && dt.containsFVar x then
        for n in [`Blackwell.Internal.comp, `Blackwell.Internal.comp₂, `Blackwell.Internal.comp₃] do
          let r ← observing? do
            let c ← mkConstWithFreshMVarLevels n
            let gs ← withReducible <| g.apply c { newGoals := .all }
            let mut found := false
            let mut rest := []
            for h in gs do
              if ← h.isAssigned then continue
              let ht ← instantiateMVars (← h.getType)
              if !found && ht.isAppOf `Blackwell.Internal then
                if ← withReducible <| isDefEq ht dt then
                  h.assign d.toExpr; found := true; continue
              rest := rest ++ [h]
            unless found do throwError "no"
            let mut out := []
            for h in rest do
              unless ← h.isAssigned do out := out ++ [h]
            return out
          if let some gs := r then return some gs
    return none
  | .const n _ =>
    for l in ((internalExt.getState (← getEnv)).find? n).getD #[] do
      if let some gs ← try? l then return some gs
    return none
  | .forallE .. =>
    for l in ((internalExt.getState (← getEnv)).find? `forall).getD #[] do
      if let some gs ← try? l then return some gs
    return none
  | _ => return none

/-- Apply `internalStep` as long as possible. Goals that remain are returned. -/
partial def internalLoop (g : MVarId) : MetaM (List MVarId) := do
  if ← g.isAssigned then return []
  let g ← (do let (_, g) ← g.intros; pure g)
  match ← internalStep g with
  | none => return [g]
  | some gs => return (← gs.mapM internalLoop).flatten

/-- Prove that a function or property is internal. Unproved parts are left as goals. -/
elab "internal" : tactic => liftMetaTactic internalLoop

end Blackwell
