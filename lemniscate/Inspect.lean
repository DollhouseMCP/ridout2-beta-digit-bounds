import LemniscateDyadic.SignedBinsAxiomsCheck

set_option autoImplicit false
set_option warningAsError true

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut num := 0
  let mut count := 0
  for mod in env.header.moduleNames, md in env.header.moduleData do
    IO.println s!"MODULE {mod}"
    if mod == `LemniscateDyadic.SignedBins || mod == `LemniscateDyadic.SignedBinsAxiomsCheck then
      count := count + 1
      for name in md.constNames do
        let deps ← collectAxioms name
        unless deps.all (fun a => allowed.contains a) do
          throwError "unapproved dependencies {name} {deps}"
        IO.println s!"CHECK {mod} {name} {deps}"
        num := num + 1
  unless count == 2 && num > 0 do
    throwError "module coverage failure"
  IO.println s!"PASS {count} modules, {num} declarations"
