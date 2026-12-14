import BetaPeriodsDirect.AxiomsCheck
import Lean.Elab.Print
import Lean.Util.CollectAxioms

/-! Audit the compiled modules, including generated declarations and helpers. -/

open Lean Elab Command

set_option maxHeartbeats 2000000 in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  let oai := (modules.filter (fun n => (`OAI).isPrefixOf n)).qsort Name.lt
  unless oai.size == 43 && !modules.contains `Mathlib &&
      !oai.contains `OAI.NumberTheory.Transcendence.CurvePeriods.ApproximationAndSubspace do
    throwError "Unexpected import closure ({oai.size} OAI modules)"
  for m in oai do
    logInfo m!"OAI_IMPORT {m}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut total : Nat := 0
  let mut named : Nat := 0
  let mut theorems : Nat := 0
  let mut used : NameSet := {}
  for m in modules, data in env.header.moduleData do
    if !(`BetaPeriodsDirect).isPrefixOf m then continue
    logInfo m!"MODULE {m} constants={data.constNames.size}"
    for n in data.constNames.qsort Name.lt do
      let some ci := env.find? n | throwError "Missing declaration {n}"
      let axs ← Lean.collectAxioms n
      for ax in axs do
        unless allowed.contains ax do throwError "Disallowed dependency {ax} in {n}"
        used := used.insert ax
      let id := mkCIdent n
      elabCommand (← `(#print axioms $id))
      total := total + 1
      if ci.isTheorem then theorems := theorems + 1
      if (`BetaPeriodsDirect).isPrefixOf n then named := named + 1
  unless total != 0 && allowed.all used.contains do throwError "Unexpected audit coverage"
  logInfo m!"AUDIT PASS total={total} namespace={named} theoremConstants={theorems} OAI={oai.size} union={used.toArray.qsort Name.lt}"
