import Ridout2Omega

#print axioms Ridout2Omega.omega_ridout2
#print axioms Ridout2Omega.omega_two_sided_blocks_pow
#print axioms Ridout2Omega.omega_two_sided_blocks_logb
#print axioms Ridout2Omega.omega_uniform_periodic_blocks
#print axioms Ridout2Omega.omega_mixed_radix_runs
#print axioms Ridout2Omega.omega_fixed_base_exponent_eq_one

open Lean in
run_cmd do
  let env ← getEnv
  let allow := #[`propext, `Classical.choice, `Quot.sound]
  for m in env.header.moduleNames, data in env.header.moduleData do
    IO.println s!"MODULE {m}"
    if m == `Ridout2Omega then
      for n in data.constNames do
        let deps ← collectAxioms n
        unless deps.all (fun a => allow.contains a) do
          throwError "unapproved dependencies of {n} are {deps}"
        IO.println s!"CHECK {m} {n} {deps}"
