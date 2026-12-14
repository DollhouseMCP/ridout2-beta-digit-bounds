import OAI.NumberTheory.Transcendence.CurvePeriods.ApproximationAndSubspace
import OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation

#print axioms OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace
#print axioms OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace
#print axioms OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent
#print axioms OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation
#print axioms OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation
#print axioms OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation
#print axioms OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation

open Lean in
run_cmd do
  let env ← getEnv
  let allow := #[`propext, `Classical.choice, `Quot.sound]
  let names := #[
    `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace,
    `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace,
    `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent,
    `OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation,
    `OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation,
    `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation,
    `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation]
  for n in names do
    unless env.contains n do throwError "missing {n}"
    let deps ← collectAxioms n
    unless deps.all (fun a => allow.contains a) do
      throwError "unapproved dependencies of {n} are {deps}"
    IO.println s!"CHECK {n} {deps}"
