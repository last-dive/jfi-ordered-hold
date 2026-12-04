import Lean.Replay
import Lean.Elab.Term
import Lean.ToExpr
import Lean.Util.ForEachExpr

open Lean

-- Obtain signatures from the verifier's toolchain while elaborating this small file,
-- not from the JFI import environment. Do not import any JFI or Mathlib module here.
private def axiomsAllowed : List (Name × List Name × String) := by_elab
  let names := [``propext, ``Classical.choice, ``Quot.sound]
  let vals ← names.mapM fun n => do
    let ci ← getConstInfo n
    unless ci matches .axiomInfo _ do throwError "expected toolchain axiom {n}"
    pure (n, ci.levelParams, reprStr ci.type)
  return toExpr vals

-- Audit adaptation: retain the submitter's kernel collector, isolate the A+B-to-C bridge.
private def targets := [`JFIC.family_value]

private def exprDeps (e : Expr) : IO NameSet := do
  let ref ← IO.mkRef ({} : NameSet)
  e.forEach fun x => do
    match x with
    | .const n _ | .proj n .. => ref.modify (·.insert n)
    | .lit (.natVal _) => ref.modify (·.insert `Nat)
    | .lit (.strVal _) => ref.modify (·.insert `String)
    | _ => pure ()
  ref.get

private def deps (ci : ConstantInfo) : IO NameSet := do
  let mut ns ← exprDeps ci.type
  if let some v := ci.value? (allowOpaque := true) then ns := ns ++ (← exprDeps v)
  match ci with
  | .inductInfo v =>
    ns := ns ++ .ofList (v.all ++ v.ctors ++ v.all.map mkRecName)
    for i in [:v.numNested] do ns := ns.insert ((mkRecName v.all.head!).appendIndexAfter (i+1))
  | .ctorInfo v => ns := ns.insert v.induct
  | .recInfo v =>
    ns := ns ++ .ofList v.all
    for rule in v.rules do ns := (ns.insert rule.ctor) ++ (← exprDeps rule.rhs)
  | .quotInfo _ => ns := ns ++ .ofList [`Eq, `Quot, `Quot.mk, `Quot.lift, `Quot.ind]
  | _ => pure ()
  return ns

abbrev Table := Std.HashMap Name ConstantInfo

private def collect (env : Environment) : IO Table := do
  let mut work := targets
  let mut got : Table := {}
  while !work.isEmpty do
    let n := work.head!
    work := work.tail!
    if got.contains n then continue
    let some ci := env.toKernelEnv.find? n | throw <| IO.userError s!"missing {n}"
    unless ci.name == n && !ci.isUnsafe && !ci.isPartial do throw <| IO.userError s!"invalid or non-total {n}"
    if ci matches .axiomInfo _ then
      unless axiomsAllowed.contains (n, ci.levelParams, reprStr ci.type) do throw <| IO.userError s!"unapproved axiom {n}"
    got := got.insert n ci
    for d in (← deps ci) do if !got.contains d then work := d :: work
  return got

private def checkTheorems (env : Environment) : IO Unit := do
  for n in targets do
    unless env.toKernelEnv.find? n matches some (.thmInfo _) do throw <| IO.userError s!"not a theorem: {n}"

private def audit : IO Unit := do
  initSearchPath (← findSysroot)
  let t₀ ← IO.monoMsNow
  let src ← importModules #[{module := `Riccati.Main}] {} (level := .private)
  checkTheorems src
  IO.println s!"loaded target theorems ({(← IO.monoMsNow)-t₀} ms)"
  let closure ← collect src
  let checkpoints := [`JFIWeighted.phaseB, `JFIWeighted.weightedHalfLink, `JFIWeighted.uniform_cell_bound,
    `JFIWeighted.schedule_gain_of_super, `JFIC.phaseC, `JFIC.gain_pos, `JFIC.gain_profile,
    `JFIC.approx_exists, `JFIC.compact_eigen, `JFIC.profile_root, `JFIC.root_unique,
    `JFIC.cell_boundary, `JFIC.segment_time, `JFIC.pole_eq_travel, `JFIC.branch_unique]
  for (n,_) in closure do
    if (`CClient).isPrefixOf n || (`JFI180).isPrefixOf n then
      throw <| IO.userError s!"unexpected client or closed-loop dependency: {n}"
  for n in checkpoints do
    unless closure.contains n do throw <| IO.userError s!"missing expected proof dependency: {n}"
  IO.println s!"checked dependencies: {checkpoints}"
  let axs := closure.toList.filterMap fun (n,ci) => if ci matches .axiomInfo _ then some n else none
  IO.println s!"collected {closure.size} constants; axioms={axs}; collect_ms={(← IO.monoMsNow)-t₀} (including load)"
  let initial ← mkEmptyEnvironment 0
  unless initial.constants.toList.isEmpty do throw <| IO.userError "expected empty kernel"
  let t ← IO.monoMsNow
  let result ← initial.replay closure
  let replayMs := (← IO.monoMsNow) - t
  checkTheorems result
  for (n,_) in result.constants.toList do
    unless closure.contains n do throw <| IO.userError s!"unexpected generated declaration: {n}"
  for (n, ci) in closure do
    let some out := result.toKernelEnv.find? n | throw <| IO.userError s!"missing after replay: {n}"
    unless ci.type == out.type && ci.levelParams == out.levelParams && ci.value? true == out.value? true do
      throw <| IO.userError s!"changed after replay: {n}"
  IO.println s!"PASS: {targets}; replay_ms={replayMs}; replay_and_postchecks_ms={(← IO.monoMsNow)-t}"

def main : IO Unit := audit
