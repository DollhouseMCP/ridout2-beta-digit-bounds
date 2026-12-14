import Ridout2
import LemniscateDyadic.TwoSided

/-! Written approximants and repetitions for the lemniscate constant.
The smooth product ignores composite entries of S on both sides. -/
noncomputable section
namespace Ridout2Omega

open Ridout2 Filter QuadraticPi.Lemniscate

theorem omega_ridout2 : Ridout2.RidoutBound QuadraticPi.Lemniscate.Omega := by
  intro S ε hε
  simp only [Ridout2.smoothPart_eq_prod]
  exact LemniscateDyadic.omega_twosided_ridout_nonzero S ε hε

theorem omega_two_sided_blocks_pow
    {b : ℕ} (hb : 2 ≤ b) {S : Finset ℕ} (hS : b.primeFactors ⊆ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i s L : ℕ, 1 ≤ s → N ≤ i + s → EqualBlocks b Omega i s L →
      (b : ℝ) ^ L * smoothPart S (prefixDiff b Omega i s).natAbs * smoothPart S (b ^ s - 1) <
        (b : ℝ) ^ ((s : ℝ) + ε * ((i : ℝ) + s)) :=
  two_sided_blocks_pow Omega_pos.ne' omega_ridout2 hb hS hε

/-- The same threshold works for every shift and overlap length. -/
theorem omega_two_sided_blocks_logb
    {b : ℕ} (hb : 2 ≤ b) {S : Finset ℕ} (hS : b.primeFactors ⊆ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i s L : ℕ, 1 ≤ s → N ≤ i + s → EqualBlocks b Omega i s L →
      (L : ℝ) + Real.logb b (smoothPart S (prefixDiff b Omega i s).natAbs) +
        Real.logb b (smoothPart S (b ^ s - 1)) < (s : ℝ) + ε * ((i : ℝ) + s) :=
  two_sided_blocks_logb Omega_pos.ne' omega_ridout2 hb hS hε

theorem omega_uniform_periodic_blocks : UniformPeriodicBlockBound Omega :=
  uniform_periodic_of_ridout Omega_pos.ne' omega_ridout2

theorem omega_mixed_radix_runs
    {b : ℕ → ℕ} (hb : ∀ i, 2 ≤ b i) {S : Finset ℕ} (hc : SmallCofactor b S)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, ExtremeRun b Omega n L →
      Real.log ((mixedRadixProd b (n + L) : ℝ) / mixedRadixProd b n) <
        ε * Real.log (mixedRadixProd b n) :=
  mixed_radix_runs Omega_pos.ne' omega_ridout2 hb hc hε

theorem omega_fixed_base_exponent_eq_one {b : ℕ} (hb : 2 ≤ b) :
    fixedBaseExponent Omega b = 1 :=
  fixed_base_exponent_of_ridout Omega_pos.ne' omega_ridout2 hb

end Ridout2Omega
