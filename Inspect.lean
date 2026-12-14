import Ridout2.AxiomsCheck

open Lean in
run_cmd do
  let env ← getEnv
  let allow := #[`propext, `Classical.choice, `Quot.sound]
  for m in env.header.moduleNames, data in env.header.moduleData do
    IO.println s!"MODULE {m}"
    if m == `Mathlib || (`OAI).isPrefixOf m then
      throwError "prohibited dependency {m}"
    if (`Ridout2).isPrefixOf m then
      for n in data.constNames do
        let deps ← collectAxioms n
        unless deps.all (fun a => allow.contains a) do
          throwError "unapproved dependencies of {n} are {deps}"
        IO.println s!"CHECK {m} {n} {deps}"
