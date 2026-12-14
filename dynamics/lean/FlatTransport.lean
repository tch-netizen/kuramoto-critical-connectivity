import Lean

/-!
A proof-term substitution, not an inference rule. Copy the statements
whose types mention changed predicates, replacing constants in their types
and proof terms. Other lemmas, including numerical checks, remain references
to the original declarations. Every new declaration goes to Lean.addDecl.
-/
open Lean
namespace Dynamics.Transport

def inputs : List Name := [
  `KuramotoCore.IsLocalMinimum,
  `KuramotoCore.localMinimum_vertex_conditions,
  `KuramotoCore.localMinimum_hessian_nonneg,
  `KuramotoCore.PhaseSymmetries.localMinimum_rotate_iff,
  `KuramotoCore.Round12.Projective.localMinimum_phase_neg,
  `KuramotoCore.QuarterSupport.synchronous_of_fourfold_synchronous]

def predicates : List Name := [
  `KuramotoCore.IsLocalMinimum,
  `KuramotoCore.Round12.Quartic.Gauge.Excluded,
  `KuramotoCore.Round12.Quartic.Gauge.Safe,
  `KuramotoCore.Round12.Current.Feasible,
  `KuramotoCore.Round12.Current.Region,
  `KuramotoCore.Round12.Current.Residual,
  `KuramotoCore.Round12.SmallArc.Excludes]

def goals : List Name := [
  `KuramotoCore.Round12.Quartic.closed_fourth_lower90,
  `KuramotoCore.Round12.orderNormSq_cap6929,
  `KuramotoCore.Round12.Current.region_of_minimum,
  `KuramotoCore.Round12.Current.Region.orient,
  `KuramotoCore.Round12.Current.Region.refined,
  `KuramotoCore.Round12.SectorTrial.Represents.excludes,
  `KuramotoCore.Round12.SmallArc.small_weights,
  `KuramotoCore.Round12.SmallArc.all_excluded]

def eligible (ci : ConstantInfo) : Bool :=
  predicates.contains ci.name || ci.type.getUsedConstants.any (fun n => predicates.contains n)

def newName (n : Name) : Name :=
  if inputs.contains n then n.replacePrefix `KuramotoCore `Dynamics.Inputs
  else if (`KuramotoCore).isPrefixOf n then n.replacePrefix `KuramotoCore `Dynamics.Flat
  else `Dynamics.FlatAux ++ n

structure Plan where
  seen : NameSet := {}
  ordered : Array Name := #[]

partial def visit (env : Environment) (n : Name) : StateT Plan CoreM Unit := do
  if (← get).seen.contains n then return
  modify fun s => {s with seen := s.seen.insert n}
  let some ci := env.find? n | throwError "absent dependency {n}"
  unless eligible ci do return
  unless inputs.contains n do
    let some val := ci.value? | throwError "missing body of {n}"
    for k in ci.type.getUsedConstants ++ val.getUsedConstants do
      visit env k
  modify fun s => {s with ordered := s.ordered.push n}

def plan : CoreM (Array Name) := do
  let env ← getEnv
  let (_,s) ← (goals.forM (visit env)).run {}
  for g in goals do
    unless s.ordered.contains g do throwError "unreached goal {g}"
  return s.ordered

def showPlan : CoreM Unit := do
  let env ← getEnv
  let ns ← plan
  logInfo m!"Number of affected declarations: {ns.size}"
  for n in ns do
    let modName := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
    logInfo m!"TRANSPORT {modName.getD .anonymous} {n} {newName n}"

def replaceNames (t : NameMap Name) (e : Expr) : Expr :=
  e.replace fun x => match x with
    | .const n us => (t.find? n).map fun k => mkConst k us
    | _ => none

def perform : CoreM Unit := do
  let env ← getEnv
  let ns ← plan
  let mut t : NameMap Name := {}
  for n in ns do
    let some ci := env.find? n | throwError "missing {n}"
    let name := newName n
    if inputs.contains n then
      unless env.contains name do throwError "supply base proof {name}"
    else
      let ty := replaceNames t ci.type
      -- The first conjunct of Residual can also occur unfolded in elimination terms.
      let vals := t.insert `KuramotoCore.Round12.WeakStray.weakDeficit `Dynamics.Flat.zeroDeficit
      let decl ← match ci with
      | .thmInfo v => pure <| Declaration.thmDecl {v with
          name, type := ty, value := replaceNames vals v.value, all := [name]}
      | .defnInfo v => pure <| Declaration.defnDecl {v with
          name, type := ty, value := replaceNames vals v.value, all := [name]}
      | _ => throwError "unsupported declaration kind {n}"
      try
        Lean.addDecl decl
      catch ex =>
        throwError "rechecking {n} as {name} failed: {ex.toMessageData}"
    t := t.insert n name
  logInfo m!"Transport plan processed {ns.size} declarations."
end Dynamics.Transport
