import LemniscateDyadic.Final
import LemniscateDyadic.FinitePrimes

noncomputable section

namespace LemniscateDyadic

open MeasureTheory QuadraticPi FinitePrimes
open scoped BigOperators

private theorem omega_denominator_ridout : DenominatorRidoutBound Lemniscate.Omega := by
  apply denominatorRidout_of_fixedBase
  intro base hb δ ν hδ hδ1 hν
  obtain ⟨Q, _, hQ⟩ := omega_partly_base base hb δ ν hδ hδ1 hν
  exact ⟨Q, fun c n hc hq hco p => hQ p (c * base ^ n) c n hq hc rfl hco⟩

/-- The denominator-only Ridout bound for the written fraction `p / q`.
The product extracts the full powers of the primes in `S` from `q`. -/
theorem omega_partly_smooth_finite_S (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → ∀ p : ℤ,
      ((∏ r ∈ S, r ^ q.factorization r : ℕ) : ℝ) * (q : ℝ) ^ (-(2 + ε)) <
        |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) - (p : ℝ) / (q : ℝ)| := by
  obtain ⟨Q, hQ2, hQ⟩ := omega_denominator_ridout S ε hε
  exact ⟨Q, hQ2, fun q hq p => by
    simpa only [Lemniscate.Omega, Lemniscate.integrand, smoothPart_eq_prod] using hQ q hq p⟩

/-- On denominators supported by `S`, the full smooth part is the denominator itself. -/
theorem omega_pure_smooth_finite_S (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → q.primeFactors ⊆ S → ∀ p : ℤ,
      (q : ℝ) ^ (-(1 + ε)) <
        |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) - (p : ℝ) / (q : ℝ)| := by
  obtain ⟨Q, hQ2, hQ⟩ := omega_denominator_ridout S ε hε
  refine ⟨Q, hQ2, fun q hq hsub p => ?_⟩
  have hq0 : 0 < q := by omega
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq0
  have hpow : (q : ℝ) * (q : ℝ) ^ (-(2 + ε)) = (q : ℝ) ^ (-(1 + ε)) := by
    calc
      _ = (q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (-(2 + ε)) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add hqR]
        congr 1
        ring
  simpa only [Lemniscate.Omega, Lemniscate.integrand,
    smoothPart_eq_self_of_primeFactors_subset hq0 hsub, hpow] using hQ q hq p

private theorem exists_smooth_rounding (x : ℝ) {S : Finset ℕ}
    (hS : ∃ r ∈ S, Nat.Prime r) (Q : ℕ) :
    ∃ q : ℕ, Q ≤ q ∧ 2 ≤ q ∧ q.primeFactors ⊆ S ∧ ∃ p : ℤ,
      |x - (p : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-1 : ℝ) := by
  obtain ⟨r, hrS, hr⟩ := hS
  let q := r ^ (Q + 1)
  have hQ : Q ≤ q := (Nat.le_succ Q).trans
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hr.two_le _))
  have hq2 : 2 ≤ q := by
    dsimp [q]
    rw [pow_succ]
    exact hr.two_le.trans (Nat.le_mul_of_pos_left r (pow_pos hr.pos Q))
  have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨p, hp⟩ := Binary.sharp_base x (q : ℝ) hqR 1
  refine ⟨q, hQ, hq2, ?_, p, ?_⟩
  · change (r ^ (Q + 1)).primeFactors ⊆ S
    rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hr]
    exact Finset.singleton_subset_iff.mpr hrS
  · simpa only [pow_one, Nat.cast_one] using hp

private theorem scaled_error_iff (x : ℝ) (p : ℤ) {q : ℕ} (hq : 0 < q) (v : ℝ) :
    |(q : ℝ) * x - (p : ℝ)| < (q : ℝ) ^ (-v) ↔
      |x - (p : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-(1 + v)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hmul : (q : ℝ) * (x - (p : ℝ) / (q : ℝ)) = (q : ℝ) * x - (p : ℝ) := by
    field_simp
  have hpow : (q : ℝ) ^ (-v) / (q : ℝ) = (q : ℝ) ^ (-(1 + v)) := by
    conv_lhs => arg 2; rw [← Real.rpow_one (q : ℝ)]
    rw [← Real.rpow_sub hqR]
    congr 1
    ring
  rw [← hmul, abs_mul, abs_of_pos hqR, mul_comm, ← lt_div_iff₀ hqR, hpow]

private theorem smooth_exponents (x : ℝ) (S : Finset ℕ) (hS : ∃ r ∈ S, Nat.Prime r)
    (hlower : ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, 2 ≤ Q ∧
      ∀ q : ℕ, Q ≤ q → q.primeFactors ⊆ S → ∀ p : ℤ,
        (q : ℝ) ^ (-(1 + ε)) < |x - (p : ℝ) / (q : ℝ)|) :
    (sSup {ν : ℝ | 0 < ν ∧ ∀ Q : ℕ, ∃ q : ℕ, Q ≤ q ∧ q.primeFactors ⊆ S ∧ ∃ p : ℤ,
      |x - (p : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-ν)} = 1) ∧
    (sSup {v : ℝ | 0 ≤ v ∧ ∀ Q : ℕ, ∃ q : ℕ, Q ≤ q ∧ q.primeFactors ⊆ S ∧ ∃ p : ℤ,
      |(q : ℝ) * x - (p : ℝ)| < (q : ℝ) ^ (-v)} = 0) := by
  let A : Set ℝ := {ν | 0 < ν ∧ ∀ Q : ℕ, ∃ q : ℕ, Q ≤ q ∧ q.primeFactors ⊆ S ∧ ∃ p : ℤ,
    |x - (p : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-ν)}
  let B : Set ℝ := {v | 0 ≤ v ∧ ∀ Q : ℕ, ∃ q : ℕ, Q ≤ q ∧ q.primeFactors ⊆ S ∧ ∃ p : ℤ,
    |(q : ℝ) * x - (p : ℝ)| < (q : ℝ) ^ (-v)}
  have hA : (1 : ℝ) ∈ A := by
    refine ⟨zero_lt_one, fun Q => ?_⟩
    obtain ⟨q, hq, _, hsub, p, hp⟩ := exists_smooth_rounding x hS Q
    exact ⟨q, hq, hsub, p, hp⟩
  have hB : (0 : ℝ) ∈ B := by
    refine ⟨le_rfl, fun Q => ?_⟩
    obtain ⟨q, hq, hq2, hsub, p, hp⟩ := exists_smooth_rounding x hS Q
    refine ⟨q, hq, hsub, p, (scaled_error_iff x p (by omega) 0).mpr ?_⟩
    simpa only [add_zero] using hp
  have hAupper : (1 : ℝ) ∈ upperBounds A := by
    intro ν hν
    by_contra! hlt
    obtain ⟨Q, _, hQ⟩ := hlower (ν - 1) (by linarith)
    obtain ⟨q, hq, hsub, p, hp⟩ := hν.2 Q
    have hbound := hQ q hq hsub p
    rw [show 1 + (ν - 1) = ν by ring] at hbound
    exact (not_lt_of_ge hbound.le) hp
  have hBupper : (0 : ℝ) ∈ upperBounds B := by
    intro v hv
    by_contra! hlt
    obtain ⟨Q, hQ2, hQ⟩ := hlower v hlt
    obtain ⟨q, hq, hsub, p, hp⟩ := hv.2 Q
    exact (not_lt_of_ge (hQ q hq hsub p).le) ((scaled_error_iff x p (by omega) v).mp hp)
  exact ⟨le_antisymm (csSup_le ⟨1, hA⟩ hAupper) (le_csSup ⟨1, hAupper⟩ hA),
    le_antisymm (csSup_le ⟨0, hB⟩ hBupper) (le_csSup ⟨0, hBupper⟩ hB)⟩

/-- A prime in `S` supplies arbitrarily large smooth denominators for the sharpness bound. -/
theorem omega_smooth_irrationality_exponent (S : Finset ℕ) (hS : ∃ r ∈ S, Nat.Prime r) :
    sSup {ν : ℝ | 0 < ν ∧ ∀ Q : ℕ, ∃ q : ℕ, Q ≤ q ∧ q.primeFactors ⊆ S ∧ ∃ p : ℤ,
      |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) -
        (p : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-ν)} = (1 : ℝ) :=
  (smooth_exponents _ S hS (omega_pure_smooth_finite_S S)).1

/-- The corresponding exponent for the scaled error on smooth denominators. -/
theorem omega_smooth_approximation_exponent (S : Finset ℕ) (hS : ∃ r ∈ S, Nat.Prime r) :
    sSup {v : ℝ | 0 ≤ v ∧ ∀ Q : ℕ, ∃ q : ℕ, Q ≤ q ∧ q.primeFactors ⊆ S ∧ ∃ p : ℤ,
      |(q : ℝ) * (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) -
        (p : ℝ)| < (q : ℝ) ^ (-v)} = (0 : ℝ) :=
  (smooth_exponents _ S hS (omega_pure_smooth_finite_S S)).2

end LemniscateDyadic
