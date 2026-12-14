import BetaPeriodsDirect.CurveMembership
import Ridout2Oai
import Ridout2.NegativeControls

/-!
# Rational beta periods and repeated blocks

Membership transfers from the explicit curve integrals to the public period
field. The approximation results additionally take irrationality as input.
For the two block inequalities the radix is d, independent of the beta parameters.
-/

namespace Ridout2Beta

open BetaPeriodsDirect Ridout2
open OAI.NumberTheory.Transcendence.CurvePeriods

variable {m a b : ℕ}

theorem beta_rational_mem_public (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) :
    (betaR ((a : ℝ) / m) ((b : ℝ) / m) : ℂ) ∈ curvePeriodField :=
  Ridout2Oai.period_inclusion (beta_rational_mem_periodField hm ha hb)

theorem betaQ_mem_public {r s : ℚ} (hr : 0 < r) (hs : 0 < s) :
    Complex.betaIntegral (r : ℂ) (s : ℂ) ∈ curvePeriodField :=
  Ridout2Oai.period_inclusion (betaQ_mem_periodField hr hs)

theorem beta_fifth_mem_public : (fifth : ℂ) ∈ curvePeriodField :=
  Ridout2Oai.period_inclusion beta_fifth_mem_periodField

theorem beta_seventh_mem_public : (betaR (1 / 7) (1 / 7) : ℂ) ∈ curvePeriodField :=
  Ridout2Oai.period_inclusion beta_seventh_mem_periodField

theorem omega_mem_public : (Omega : ℂ) ∈ curvePeriodField :=
  Ridout2Oai.period_inclusion omega_mem_periodField

theorem pi_div_omega_mem_public : (ratio : ℂ) ∈ curvePeriodField :=
  Ridout2Oai.period_inclusion pi_div_omega_mem_periodField

theorem beta_rational_ridout2
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hi : Irrational (betaR ((a : ℝ) / m) ((b : ℝ) / m))) :
    RidoutBound (betaR ((a : ℝ) / m) ((b : ℝ) / m)) :=
  Ridout2Oai.curvePeriod_ridout (beta_rational_mem_public hm ha hb) hi

theorem beta_rational_two_sided_blocks_pow
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hi : Irrational (betaR ((a : ℝ) / m) ((b : ℝ) / m)))
    {d : ℕ} (hd : 2 ≤ d) {S : Finset ℕ} (hS : d.primeFactors ⊆ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i s L : ℕ, 1 ≤ s → N ≤ i + s →
      EqualBlocks d (betaR ((a : ℝ) / m) ((b : ℝ) / m)) i s L →
      (d : ℝ) ^ L * smoothPart S (prefixDiff d (betaR ((a : ℝ) / m) ((b : ℝ) / m)) i s).natAbs *
        smoothPart S (d ^ s - 1) < (d : ℝ) ^ ((s : ℝ) + ε * ((i : ℝ) + s)) :=
  two_sided_blocks_pow hi.ne_zero (beta_rational_ridout2 hm ha hb hi) hd hS hε

theorem beta_rational_two_sided_blocks_logb
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hi : Irrational (betaR ((a : ℝ) / m) ((b : ℝ) / m)))
    {d : ℕ} (hd : 2 ≤ d) {S : Finset ℕ} (hS : d.primeFactors ⊆ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i s L : ℕ, 1 ≤ s → N ≤ i + s →
      EqualBlocks d (betaR ((a : ℝ) / m) ((b : ℝ) / m)) i s L →
      (L : ℝ) + Real.logb d (smoothPart S (prefixDiff d (betaR ((a : ℝ) / m) ((b : ℝ) / m)) i s).natAbs) +
        Real.logb d (smoothPart S (d ^ s - 1)) < (s : ℝ) + ε * ((i : ℝ) + s) :=
  two_sided_blocks_logb hi.ne_zero (beta_rational_ridout2 hm ha hb hi) hd hS hε

theorem beta_rational_fixed_base_exponent_eq_one
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hi : Irrational (betaR ((a : ℝ) / m) ((b : ℝ) / m)))
    {d : ℕ} (hd : 2 ≤ d) :
    fixedBaseExponent (betaR ((a : ℝ) / m) ((b : ℝ) / m)) d = 1 :=
  fixed_base_exponent_of_ridout hi.ne_zero (beta_rational_ridout2 hm ha hb hi) hd

theorem beta_fifth_ridout2 (hi : Irrational fifth) :
    RidoutBound fifth :=
  Ridout2Oai.curvePeriod_ridout beta_fifth_mem_public hi

theorem beta_fifth_two_sided_blocks_pow (hi : Irrational fifth)
    {d : ℕ} (hd : 2 ≤ d) {S : Finset ℕ} (hS : d.primeFactors ⊆ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i s L : ℕ, 1 ≤ s → N ≤ i + s →
      EqualBlocks d fifth i s L →
      (d : ℝ) ^ L * smoothPart S (prefixDiff d fifth i s).natAbs *
        smoothPart S (d ^ s - 1) < (d : ℝ) ^ ((s : ℝ) + ε * ((i : ℝ) + s)) :=
  two_sided_blocks_pow hi.ne_zero (beta_fifth_ridout2 hi) hd hS hε

theorem beta_fifth_two_sided_blocks_logb (hi : Irrational fifth)
    {d : ℕ} (hd : 2 ≤ d) {S : Finset ℕ} (hS : d.primeFactors ⊆ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i s L : ℕ, 1 ≤ s → N ≤ i + s →
      EqualBlocks d fifth i s L →
      (L : ℝ) + Real.logb d (smoothPart S (prefixDiff d fifth i s).natAbs) +
        Real.logb d (smoothPart S (d ^ s - 1)) < (s : ℝ) + ε * ((i : ℝ) + s) :=
  two_sided_blocks_logb hi.ne_zero (beta_fifth_ridout2 hi) hd hS hε

theorem beta_fifth_fixed_base_exponent_eq_one (hi : Irrational fifth)
    {d : ℕ} (hd : 2 ≤ d) :
    fixedBaseExponent fifth d = 1 :=
  fixed_base_exponent_of_ridout hi.ne_zero (beta_fifth_ridout2 hi) hd

theorem beta_seventh_ridout2 (hi : Irrational (betaR (1 / 7) (1 / 7))) :
    RidoutBound (betaR (1 / 7) (1 / 7)) :=
  Ridout2Oai.curvePeriod_ridout beta_seventh_mem_public hi

theorem beta_seventh_two_sided_blocks_logb (hi : Irrational (betaR (1 / 7) (1 / 7)))
    {d : ℕ} (hd : 2 ≤ d) {S : Finset ℕ} (hS : d.primeFactors ⊆ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i s L : ℕ, 1 ≤ s → N ≤ i + s →
      EqualBlocks d (betaR (1 / 7) (1 / 7)) i s L →
      (L : ℝ) + Real.logb d (smoothPart S (prefixDiff d (betaR (1 / 7) (1 / 7)) i s).natAbs) +
        Real.logb d (smoothPart S (d ^ s - 1)) < (s : ℝ) + ε * ((i : ℝ) + s) :=
  two_sided_blocks_logb hi.ne_zero (beta_seventh_ridout2 hi) hd hS hε

theorem omega_ridout2_cond (hi : Irrational Omega) :
    RidoutBound Omega :=
  Ridout2Oai.curvePeriod_ridout omega_mem_public hi

theorem omega_two_sided_blocks_logb_cond (hi : Irrational Omega)
    {d : ℕ} (hd : 2 ≤ d) {S : Finset ℕ} (hS : d.primeFactors ⊆ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i s L : ℕ, 1 ≤ s → N ≤ i + s →
      EqualBlocks d Omega i s L →
      (L : ℝ) + Real.logb d (smoothPart S (prefixDiff d Omega i s).natAbs) +
        Real.logb d (smoothPart S (d ^ s - 1)) < (s : ℝ) + ε * ((i : ℝ) + s) :=
  two_sided_blocks_logb hi.ne_zero (omega_ridout2_cond hi) hd hS hε

theorem pi_div_omega_ridout2 (hi : Irrational ratio) :
    RidoutBound ratio :=
  Ridout2Oai.curvePeriod_ridout pi_div_omega_mem_public hi

theorem pi_div_omega_two_sided_blocks_pow (hi : Irrational ratio)
    {d : ℕ} (hd : 2 ≤ d) {S : Finset ℕ} (hS : d.primeFactors ⊆ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i s L : ℕ, 1 ≤ s → N ≤ i + s →
      EqualBlocks d ratio i s L →
      (d : ℝ) ^ L * smoothPart S (prefixDiff d ratio i s).natAbs *
        smoothPart S (d ^ s - 1) < (d : ℝ) ^ ((s : ℝ) + ε * ((i : ℝ) + s)) :=
  two_sided_blocks_pow hi.ne_zero (pi_div_omega_ridout2 hi) hd hS hε

theorem pi_div_omega_two_sided_blocks_logb (hi : Irrational ratio)
    {d : ℕ} (hd : 2 ≤ d) {S : Finset ℕ} (hS : d.primeFactors ⊆ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i s L : ℕ, 1 ≤ s → N ≤ i + s →
      EqualBlocks d ratio i s L →
      (L : ℝ) + Real.logb d (smoothPart S (prefixDiff d ratio i s).natAbs) +
        Real.logb d (smoothPart S (d ^ s - 1)) < (s : ℝ) + ε * ((i : ℝ) + s) :=
  two_sided_blocks_logb hi.ne_zero (pi_div_omega_ridout2 hi) hd hS hε

theorem pi_div_omega_fixed_base_exponent_eq_one (hi : Irrational ratio)
    {d : ℕ} (hd : 2 ≤ d) :
    fixedBaseExponent ratio d = 1 :=
  fixed_base_exponent_of_ridout hi.ne_zero (pi_div_omega_ridout2 hi) hd

/-- The rational period B(1,1) admits exact written fractions at every scale. -/
theorem beta_one_one_not_ridout : ¬ RidoutBound (betaR 1 1) := by
  simpa only [beta_one_one_eq_one, Rat.cast_one] using
    (nonzero_rational_fails (r := 1) one_ne_zero)

end Ridout2Beta
