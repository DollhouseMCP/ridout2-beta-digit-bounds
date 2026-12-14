import Ridout2Beta
import Lean.Elab.Print
import Lean.Util.CollectAxioms

/-! Check the required theorem names, then audit every constant by owning module. -/

open Lean Elab Command

set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let expected := #[
    `Ridout2Beta.beta_rational_mem_public,
    `Ridout2Beta.betaQ_mem_public,
    `Ridout2Beta.beta_fifth_mem_public,
    `Ridout2Beta.beta_seventh_mem_public,
    `Ridout2Beta.omega_mem_public,
    `Ridout2Beta.pi_div_omega_mem_public,
    `Ridout2Beta.beta_rational_ridout2,
    `Ridout2Beta.beta_rational_two_sided_blocks_pow,
    `Ridout2Beta.beta_rational_two_sided_blocks_logb,
    `Ridout2Beta.beta_rational_fixed_base_exponent_eq_one,
    `Ridout2Beta.beta_fifth_ridout2,
    `Ridout2Beta.beta_fifth_two_sided_blocks_pow,
    `Ridout2Beta.beta_fifth_two_sided_blocks_logb,
    `Ridout2Beta.beta_fifth_fixed_base_exponent_eq_one,
    `Ridout2Beta.beta_seventh_ridout2,
    `Ridout2Beta.beta_seventh_two_sided_blocks_logb,
    `Ridout2Beta.omega_ridout2_cond,
    `Ridout2Beta.omega_two_sided_blocks_logb_cond,
    `Ridout2Beta.pi_div_omega_ridout2,
    `Ridout2Beta.pi_div_omega_two_sided_blocks_pow,
    `Ridout2Beta.pi_div_omega_two_sided_blocks_logb,
    `Ridout2Beta.pi_div_omega_fixed_base_exponent_eq_one,
    `Ridout2Beta.beta_one_one_not_ridout]
  let mods := env.header.moduleNames
  let oai := mods.filter (fun n => (`OAI).isPrefixOf n)
  for m in #[`Ridout2Oai, `BetaPeriodsDirect.RegularBeta, `BetaPeriodsDirect.CurveMembership,
      `Ridout2.NegativeControls, `Ridout2Beta] do
    unless mods.contains m do throwError "Missing import {m}"
  let mut seen : Nat := 0
  let mut thms : Nat := 0
  let mut used : NameSet := {}
  for m in mods, data in env.header.moduleData do
    if m != `Ridout2Beta then continue
    for n in expected do
      unless data.constNames.contains n do throwError "Missing theorem {n}"
      let some ci := env.find? n | throwError "Unknown declaration {n}"
      unless ci.isTheorem do throwError "Expected a theorem at {n}"
    for n in data.constNames.qsort Name.lt do
      let some ci := env.find? n | throwError "Unknown constant {n}"
      let deps ← Lean.collectAxioms n
      for dep in deps do
        unless allowed.contains dep do throwError "Rejected dependency {dep} in {n}"
        used := used.insert dep
      let id := mkCIdent n
      elabCommand (← `(#print axioms $id:ident))
      if ci.isTheorem then thms := thms + 1
      seen := seen + 1
  unless seen >= expected.size && expected.size == 23 do throwError "Incomplete audit"
  logInfo m!"AUDIT PASS required={expected.size} constants={seen} theoremConstants={thms} OAIImports={oai.size} union={used.toArray.qsort Name.lt}"

/-! Use each compiled theorem at the requested type, spelling out both named
beta values and the quotient. These declarations are outside the proof module. -/
namespace SignatureChecks

open BetaPeriodsDirect Ridout2
open OAI.NumberTheory.Transcendence.CurvePeriods

abbrev Public (x : ℝ) : Prop := (x : ℂ) ∈ curvePeriodField

abbrev Powers (x : ℝ) : Prop :=
  ∀ {b : ℕ}, 2 ≤ b → ∀ {S : Finset ℕ}, b.primeFactors ⊆ S → ∀ {ε : ℝ}, 0 < ε →
    ∃ N : ℕ, ∀ i s L : ℕ, 1 ≤ s → N ≤ i + s → EqualBlocks b x i s L →
      (b : ℝ) ^ L * smoothPart S (prefixDiff b x i s).natAbs * smoothPart S (b ^ s - 1) <
        (b : ℝ) ^ ((s : ℝ) + ε * ((i : ℝ) + s))

abbrev Logs (x : ℝ) : Prop :=
  ∀ {b : ℕ}, 2 ≤ b → ∀ {S : Finset ℕ}, b.primeFactors ⊆ S → ∀ {ε : ℝ}, 0 < ε →
    ∃ N : ℕ, ∀ i s L : ℕ, 1 ≤ s → N ≤ i + s → EqualBlocks b x i s L →
      (L : ℝ) + Real.logb b (smoothPart S (prefixDiff b x i s).natAbs) +
        Real.logb b (smoothPart S (b ^ s - 1)) < (s : ℝ) + ε * ((i : ℝ) + s)

abbrev Exponent (x : ℝ) : Prop :=
  ∀ {b : ℕ}, 2 ≤ b → fixedBaseExponent x b = 1

abbrev Conditional (P : ℝ → Prop) (x : ℝ) : Prop := Irrational x → P x

abbrev RationalBeta (P : ℝ → Prop) : Prop :=
  ∀ {m a b : ℕ}, 0 < m → 0 < a → 0 < b → P (betaR ((a : ℝ) / m) ((b : ℝ) / m))

example : RationalBeta Public := @Ridout2Beta.beta_rational_mem_public
example : ∀ {r s : ℚ}, 0 < r → 0 < s →
    Complex.betaIntegral (r : ℂ) (s : ℂ) ∈ curvePeriodField := @Ridout2Beta.betaQ_mem_public
example : RationalBeta (Conditional RidoutBound) := @Ridout2Beta.beta_rational_ridout2
example : RationalBeta (Conditional Powers) := @Ridout2Beta.beta_rational_two_sided_blocks_pow
example : RationalBeta (Conditional Logs) := @Ridout2Beta.beta_rational_two_sided_blocks_logb
example : RationalBeta (Conditional Exponent) := @Ridout2Beta.beta_rational_fixed_base_exponent_eq_one

example : Public (betaR (1/5) (1/5)) := Ridout2Beta.beta_fifth_mem_public
example : Conditional RidoutBound (betaR (1/5) (1/5)) := Ridout2Beta.beta_fifth_ridout2
example : Conditional Powers (betaR (1/5) (1/5)) := Ridout2Beta.beta_fifth_two_sided_blocks_pow
example : Conditional Logs (betaR (1/5) (1/5)) := Ridout2Beta.beta_fifth_two_sided_blocks_logb
example : Conditional Exponent (betaR (1/5) (1/5)) := Ridout2Beta.beta_fifth_fixed_base_exponent_eq_one

example : Public (betaR (1/7) (1/7)) := Ridout2Beta.beta_seventh_mem_public
example : Conditional RidoutBound (betaR (1/7) (1/7)) := Ridout2Beta.beta_seventh_ridout2
example : Conditional Logs (betaR (1/7) (1/7)) := Ridout2Beta.beta_seventh_two_sided_blocks_logb

example : Public Omega := Ridout2Beta.omega_mem_public
example : Conditional RidoutBound Omega := Ridout2Beta.omega_ridout2_cond
example : Conditional Logs Omega := Ridout2Beta.omega_two_sided_blocks_logb_cond

example : Public (Real.pi / Omega) := Ridout2Beta.pi_div_omega_mem_public
example : Conditional RidoutBound (Real.pi / Omega) := Ridout2Beta.pi_div_omega_ridout2
example : Conditional Powers (Real.pi / Omega) := Ridout2Beta.pi_div_omega_two_sided_blocks_pow
example : Conditional Logs (Real.pi / Omega) := Ridout2Beta.pi_div_omega_two_sided_blocks_logb
example : Conditional Exponent (Real.pi / Omega) := Ridout2Beta.pi_div_omega_fixed_base_exponent_eq_one

example : Public (betaR 1 1) ∧ ¬ RidoutBound (betaR 1 1) := by
  refine ⟨?_, Ridout2Beta.beta_one_one_not_ridout⟩
  rw [beta_one_one_eq_one]
  simpa only [Public, Complex.ofReal_one] using (one_mem curvePeriodField)

end SignatureChecks
