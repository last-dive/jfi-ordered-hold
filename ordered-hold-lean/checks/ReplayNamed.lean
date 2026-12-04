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

-- Four separate closures. Historical module imports alone do not satisfy these checks.
private def groups : List (String × List Name × List Name) := [
  ("T1", [`JFID.theoremOne, `NamedClient.extrema, `NamedClient.vector_action, `JFID.cellK_unique,
    `JFID.ProofTests.cellK_not_positive, `JFID.ProofTests.two_channel_ties],
    [`JFIWeighted.phaseB, `JFID.kernel_rows, `JFID.compact_of_rows, `JFID.symmetric_of_acts,
     `JFID.kernel_cell, `JFID.spectral_of_acts, `JFIC.gain_profile, `JFID.norm_vecLink, `JFID.vec_protocol]),
  ("L2", [`JFID.lemmaTwo, `JFID.lemmaTwo_L1, `NamedClient.packing, `JFID.ProofTests.singular_sqrtClock,
    `JFID.ProofTests.sqrtClock_widths, `JFID.ProofTests.singular_no_extension],
    [`JFID.lemmaTwo_grid, `JFID.lemmaTwo_grid_prefix, `JFIWeighted.prefix_to_exp,
     `JFID.packing_congr_ae, `JFID.Partition.fill_on_cell]),
  ("T3", [`JFID.theoremThree, `NamedClient.root], [`JFI.phaseOne, `JFI.unique_sharp_root, `JFI.uniform_norm_eq]),
  ("C4", [`JFID.CL.corollaryFour, `NamedClient.feedback, `NamedClient.paper_matrix,
    `JFID.CL.represents_timings, `JFID.CL.uniform_legal, `JFID.CL.radius_greatest, `JFID.CL.ClosedTests.prescribed_rate_test,
    `JFID.CL.ClosedTests.zero_rate_test, `JFID.CL.ClosedTests.exact_zero_radius,
    `JFID.CL.ClosedTests.reject_shifted_row],
    [`JFID.CL.physical_iff, `JFID.CL.wellposed, `JFID.CL.start_cost, `JFID.CL.hard_port,
     `JFID.CL.hard_blocks, `JFID.CL.storage_balance, `JFID.CL.lmi_quad, `JFID.CL.lmi_inflate,
     `JFID.CL.preserves_age_witness, `JFID.gain_inflate, `JFID.gain_age])]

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

private def collect (targets : List Name) (env : Environment) : IO Table := do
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

private def checkTheorems (targets : List Name) (env : Environment) : IO Unit := do
  for n in targets do
    unless env.toKernelEnv.find? n matches some (.thmInfo _) do throw <| IO.userError s!"not a theorem: {n}"

private def audit (targets checkpoints : List Name) : IO Unit := do
  initSearchPath (← findSysroot)
  let t₀ ← IO.monoMsNow
  let src ← importModules #[{module := `Acceptance23}] {} (level := .private)
  checkTheorems targets src
  IO.println s!"loaded target theorems ({(← IO.monoMsNow)-t₀} ms)"
  let closure ← collect targets src
  for n in [`JFI180.separation180, `JFI180.rate, `JFI180.h1, `JFI180.h2, `JFI180.d,
            `JFI180.H, `JFI180.hard_weighted, `JFI180.cert_diss] do
    if closure.contains n then throw <| IO.userError s!"unexpected fixed-plant dependency: {n}"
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
  checkTheorems targets result
  for (n,_) in result.constants.toList do
    unless closure.contains n do throw <| IO.userError s!"unexpected generated declaration: {n}"
  for (n, ci) in closure do
    let some out := result.toKernelEnv.find? n | throw <| IO.userError s!"missing after replay: {n}"
    unless ci.type == out.type && ci.levelParams == out.levelParams && ci.value? true == out.value? true do
      throw <| IO.userError s!"changed after replay: {n}"
  IO.println s!"PASS: {targets}; replay_ms={replayMs}; replay_and_postchecks_ms={(← IO.monoMsNow)-t}"

def main (args : List String) : IO Unit := do
  let [key] := args | throw <| IO.userError "expected one group: T1 L2 T3 C4"
  let some (_, ns, ds) := groups.find? (fun g => g.1 == key) | throw <| IO.userError "unknown group"
  audit ns ds
