import Ridout2Oai

#print axioms Ridout2Oai.pair_height
#print axioms Ridout2Oai.norm_at_prime
#print axioms Ridout2Oai.curvePeriod_cover
#print axioms Ridout2Oai.curvePeriod_ridout
#print axioms Ridout2Oai.integral_word
#print axioms Ridout2Oai.period_inclusion
#print axioms Ridout2Oai.exp_criterion
#print axioms Ridout2Oai.log2_data
#print axioms Ridout2Oai.arctan_half_data
#print axioms Ridout2Oai.pi_ridout2
#print axioms Ridout2Oai.log2_ridout2
#print axioms Ridout2Oai.arctan_half_ridout2
#print axioms Ridout2Oai.pi_two_sided_blocks_pow
#print axioms Ridout2Oai.pi_two_sided_blocks_logb
#print axioms Ridout2Oai.pi_mixed_radix_runs
#print axioms Ridout2Oai.pi_uniform_periodic_blocks
#print axioms Ridout2Oai.pi_fixed_base_exponent_eq_one
#print axioms Ridout2Oai.log2_two_sided_blocks_pow
#print axioms Ridout2Oai.log2_two_sided_blocks_logb
#print axioms Ridout2Oai.log2_fixed_base_exponent_eq_one
#print axioms Ridout2Oai.arctan_half_two_sided_blocks_pow
#print axioms Ridout2Oai.arctan_half_two_sided_blocks_logb
#print axioms Ridout2Oai.arctan_half_fixed_base_exponent_eq_one

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allow := #[`propext, `Classical.choice, `Quot.sound]
  let printed := #[`Ridout2Oai.pair_height,
    `Ridout2Oai.norm_at_prime,
    `Ridout2Oai.curvePeriod_cover,
    `Ridout2Oai.curvePeriod_ridout,
    `Ridout2Oai.integral_word,
    `Ridout2Oai.period_inclusion,
    `Ridout2Oai.exp_criterion,
    `Ridout2Oai.log2_data,
    `Ridout2Oai.arctan_half_data,
    `Ridout2Oai.pi_ridout2,
    `Ridout2Oai.log2_ridout2,
    `Ridout2Oai.arctan_half_ridout2,
    `Ridout2Oai.pi_two_sided_blocks_pow,
    `Ridout2Oai.pi_two_sided_blocks_logb,
    `Ridout2Oai.pi_mixed_radix_runs,
    `Ridout2Oai.pi_uniform_periodic_blocks,
    `Ridout2Oai.pi_fixed_base_exponent_eq_one,
    `Ridout2Oai.log2_two_sided_blocks_pow,
    `Ridout2Oai.log2_two_sided_blocks_logb,
    `Ridout2Oai.log2_fixed_base_exponent_eq_one,
    `Ridout2Oai.arctan_half_two_sided_blocks_pow,
    `Ridout2Oai.arctan_half_two_sided_blocks_logb,
    `Ridout2Oai.arctan_half_fixed_base_exponent_eq_one]
  let mut found := false
  for m in env.header.moduleNames, data in env.header.moduleData do
    if m == `Ridout2Oai then
      found := true
      for n in printed do
        unless data.constNames.contains n do throwError "missing {n}"
      for n in data.constNames do
        unless printed.contains n do
          let id := mkCIdent n
          elabCommand (← `(#print axioms $id:ident))
        let deps ← collectAxioms n
        unless deps.all (fun a => allow.contains a) do
          throwError "unapproved dependencies of {n} are {deps}"
        IO.println s!"CHECK {n} {deps}"
      IO.println s!"TOTAL {data.constNames.size}"
  unless found do throwError "module absent"

