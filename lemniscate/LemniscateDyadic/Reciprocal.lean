import LemniscateDyadic.Affine
import LemniscateDyadic.Corollaries
import LemniscateDyadic.TwoSided

namespace LemniscateDyadic

open MeasureTheory QuadraticPi FinitePrimes
open scoped BigOperators

/-- Both smooth factors are preserved when the written numerator and denominator are exchanged. -/
theorem omega_inv_twosided_ridout_nonzero (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 →
      ((∏ r ∈ S, r ^ p.natAbs.factorization r : ℕ) : ℝ) *
        ((∏ r ∈ S, r ^ q.factorization r : ℕ) : ℝ) * (q : ℝ) ^ (-(2 + ε)) <
        |(2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)))⁻¹ - (p : ℝ) / q| := by
  let x := Lemniscate.Omega
  have hx : 0 < x := Lemniscate.Omega_pos
  have hxi := inv_pos.mpr hx
  change ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 →
    _ < |x⁻¹ - (p : ℝ) / q|
  simp only [← smoothPart_eq_prod]
  let C := 3 * x⁻¹ / 2
  have hC : 0 < C := by positivity
  obtain ⟨Q₀, _, hswap⟩ := omega_twosided_ridout_nonzero S (ε / 2) (half_pos hε)
  obtain ⟨Q₁, hQ₁⟩ := exists_nat_ge (2 * (Q₀ : ℝ) * x)
  obtain ⟨Q₂, hsmall⟩ := eventually_small_negative_power (half_pos hε)
    (lt_min (show (0 : ℝ) < 1 / 3 by norm_num)
      (div_pos (Real.rpow_pos_of_pos hC _) hx : 0 < C ^ (-(1 + ε / 2)) / x))
  refine ⟨max 2 (max Q₁ Q₂), le_max_left _ _, fun p q hq hp => ?_⟩
  have hq0 : 0 < q := zero_lt_two.trans_le ((le_max_left _ _).trans hq)
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq0
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq0
  have hQ₁q : Q₁ ≤ q := (le_max_left _ _).trans ((le_max_right _ _).trans hq)
  have hQ₂q : Q₂ ≤ q := (le_max_right _ _).trans ((le_max_right _ _).trans hq)
  have hsmallq := hsmall q hQ₂q
  let y : ℝ := (p : ℝ) / q
  change _ < |x⁻¹ - y|
  by_cases hclose : |x⁻¹ - y| < x⁻¹ / 2
  · have hy := abs_lt.mp hclose
    have hylo : x⁻¹ / 2 ≤ y := by linarith
    have hyhi : y ≤ C := by dsimp [C]; linarith
    have hy0 : 0 < y := (half_pos hxi).trans_le hylo
    have hpR : 0 < (p : ℝ) := (div_pos_iff_of_pos_right hqR).mp hy0
    have hpa : (p.natAbs : ℝ) = (p : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg hpR.le]
    have hpq : (p : ℝ) = y * (q : ℝ) := (div_mul_cancel₀ _ hqR.ne').symm
    have hQp : Q₀ ≤ p.natAbs := by
      have ht : 2 * (Q₀ : ℝ) * x ≤ q := hQ₁.trans (by exact_mod_cast hQ₁q)
      have hQy : (Q₀ : ℝ) ≤ (x⁻¹ / 2) * q := by
        rw [inv_eq_one_div, div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith only [ht]
      have hh := hQy.trans (mul_le_mul_of_nonneg_right hylo hqR.le)
      rw [← hpq, ← hpa] at hh
      exact_mod_cast hh
    have hs := hswap (q : ℤ) p.natAbs hQp (by exact_mod_cast hq0.ne')
    simp only [Int.natAbs_natCast, Int.cast_natCast, ← smoothPart_eq_prod, hpa] at hs
    change _ < |x - (q : ℝ) / (p : ℝ)| at hs
    have hid : x⁻¹ - y = (y / x) * ((q : ℝ) / (p : ℝ) - x) := by
      dsimp [y]
      field_simp
    rw [hid, abs_mul, abs_of_pos (div_pos hy0 hx), abs_sub_comm ((q : ℝ) / (p : ℝ))]
    have hpow : y / x * ((p : ℝ) ^ (-(2 + ε / 2))) =
        (y ^ (-(1 + ε / 2)) / x) * (q : ℝ) ^ (-(2 + ε / 2)) := by
      rw [hpq, Real.mul_rpow hy0.le hqR.le]
      have he : y * y ^ (-(2 + ε / 2)) = y ^ (-(1 + ε / 2)) := by
        nth_rw 1 [← Real.rpow_one y]
        rw [← Real.rpow_add hy0]
        congr 1
        ring
      rw [← he]
      ring
    have hfactor : (q : ℝ) ^ (-(2 + ε)) ≤ y / x * (p : ℝ) ^ (-(2 + ε / 2)) := by
      rw [hpow, show -(2 + ε) = -(ε / 2) + -(2 + ε / 2) by ring, Real.rpow_add hqR]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (hsmallq.trans_le (min_le_right _ _)).le.trans
        (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hy0 hyhi (by linarith)) hx.le)
    calc
      _ ≤ ((smoothPart S p.natAbs : ℝ) * (smoothPart S q : ℝ)) *
          (y / x * (p : ℝ) ^ (-(2 + ε / 2))) :=
        mul_le_mul_of_nonneg_left hfactor (by positivity)
      _ = (y / x) * ((smoothPart S q : ℝ) * (smoothPart S p.natAbs : ℝ) *
          (p : ℝ) ^ (-(2 + ε / 2))) := by ring
      _ < _ := mul_lt_mul_of_pos_left hs (div_pos hy0 hx)
  · have he : x⁻¹ / 2 ≤ |x⁻¹ - y| := le_of_not_gt hclose
    have htri := abs_sub_abs_le_abs_sub y x⁻¹
    rw [abs_of_pos hxi, abs_sub_comm y] at htri
    have hybound : |y| ≤ 3 * |x⁻¹ - y| := by linarith
    have hpow : (q : ℝ) ^ (-ε) < 1 / 3 :=
      (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith : -ε ≤ -(ε / 2))).trans_lt
        (hsmallq.trans_le (min_le_left _ _))
    refine (twosided_rhs_le S ε p q hp hq0).trans_lt ?_
    change |y| * (q : ℝ) ^ (-ε) < _
    calc
      _ ≤ 3 * |x⁻¹ - y| * (q : ℝ) ^ (-ε) := mul_le_mul_of_nonneg_right hybound (by positivity)
      _ < 3 * |x⁻¹ - y| * (1 / 3) := mul_lt_mul_of_pos_left hpow (mul_pos (by norm_num) ((half_pos hxi).trans_le he))
      _ = _ := by ring

theorem omega_inv_twosided_ridout_reduced (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 → Nat.Coprime p.natAbs q →
      ((∏ r ∈ S, r ^ p.natAbs.factorization r : ℕ) : ℝ) *
        ((∏ r ∈ S, r ^ q.factorization r : ℕ) : ℝ) * (q : ℝ) ^ (-(2 + ε)) <
        |(2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)))⁻¹ - (p : ℝ) / q| := by
  obtain ⟨Q, hQ2, hQ⟩ := omega_inv_twosided_ridout_nonzero S ε hε
  exact ⟨Q, hQ2, fun p q hq hp _ => hQ p q hq hp⟩

theorem omega_inv_S_unit_ridout (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 →
      p.natAbs.primeFactors ⊆ S → q.primeFactors ⊆ S →
      (q : ℝ) ^ (-ε) <
        |(2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)))⁻¹ - (p : ℝ) / q| :=
  Internal.s_unit_bound_of_twosided (inv_pos.mpr Lemniscate.Omega_pos) S
    (omega_inv_twosided_ridout_nonzero S) ε hε

private theorem reciprocal_denominator_bound : DenominatorRidoutBound Lemniscate.Omega⁻¹ := by
  intro S ε hε
  have hx := inv_pos.mpr Lemniscate.Omega_pos
  obtain ⟨Q₀, hQ₀, hbound⟩ := omega_inv_twosided_ridout_nonzero S ε hε
  obtain ⟨Q₁, hsmall⟩ := eventually_small_negative_power hε hx
  refine ⟨max Q₀ Q₁, hQ₀.trans (le_max_left _ _), fun q hq p => ?_⟩
  have hq0 := zero_lt_two.trans_le (hQ₀.trans ((le_max_left _ _).trans hq))
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq0
  by_cases hp : p = 0
  · simp only [hp, Int.cast_zero, zero_div, sub_zero, abs_of_pos hx]
    calc
      _ ≤ (q : ℝ) * (q : ℝ) ^ (-(2 + ε)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast smoothPart_le S hq0) (by positivity)
      _ = (q : ℝ) ^ (-(1 + ε)) := by
        nth_rw 1 [← Real.rpow_one (q : ℝ)]
        rw [← Real.rpow_add hqR]
        congr 1
        ring
      _ ≤ (q : ℝ) ^ (-ε) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq0) (by linarith)
      _ < _ := hsmall q ((le_max_right _ _).trans hq)
  · have h := hbound p q ((le_max_left _ _).trans hq) hp
    simp only [← smoothPart_eq_prod] at h
    have hs : (1 : ℝ) ≤ smoothPart S p.natAbs := by exact_mod_cast smoothPart_pos S p.natAbs
    apply lt_of_le_of_lt _ h
    calc
      _ = 1 * (smoothPart S q : ℝ) * (q : ℝ) ^ (-(2 + ε)) := by rw [one_mul]
      _ ≤ _ := by gcongr

theorem omega_inv_partly_smooth_finite_S (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → ∀ p : ℤ,
      ((∏ r ∈ S, r ^ q.factorization r : ℕ) : ℝ) * (q : ℝ) ^ (-(2 + ε)) <
        |(2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)))⁻¹ - (p : ℝ) / q| := by
  simpa only [smoothPart_eq_prod, Lemniscate.Omega, Lemniscate.integrand] using
    reciprocal_denominator_bound S ε hε

theorem omega_inv_partly_base (b : ℕ) (hb : 2 ≤ b) :
    ∀ (δ ν : ℝ), 0 ≤ δ → δ ≤ 1 → 1 + δ < ν →
      ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q c n : ℕ), Q ≤ q →
        1 ≤ c → q = c * b ^ n → (c : ℝ) ≤ (q : ℝ) ^ δ →
        (q : ℝ) ^ (-ν) <
          |(2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)))⁻¹ - (p : ℝ) / q| :=
  Internal.partly_base_of_denominator_bound reciprocal_denominator_bound b hb

theorem omega_inv_base_irrationality_exponent (b : ℕ) (hb : 2 ≤ b) :
    let x := (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)))⁻¹
    sSup {ν : ℝ | 0 < ν ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℤ,
      |x - (p : ℝ) / (b : ℝ) ^ n| < (b : ℝ) ^ (-(n : ℝ) * ν)} = (1 : ℝ) :=
  (Binary.exponents_base _ (b : ℝ) (by exact_mod_cast (by omega : 0 < b))
    (Binary.pure_of_partly_base _ b hb (fun δ ν hδ hδ1 =>
      omega_inv_partly_base b hb δ ν hδ hδ1.le))).1

theorem omega_inv_equal_block_separation (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) :
    let x := (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)))⁻¹
    let digit := fun j : ℕ => ⌊(b : ℝ) ^ (j + 1) * x⌋ - (b : ℤ) * ⌊(b : ℝ) ^ j * x⌋
    ∃ N : ℕ, ∀ i s L : ℕ, 1 ≤ s → N ≤ i + s →
      (∀ j < L, digit (i + j) = digit (i + s + j)) →
      (L : ℝ) < s + ε * ((i + s : ℕ) : ℝ) :=
  Internal.equal_block_separation reciprocal_denominator_bound b hb ε hε

end LemniscateDyadic
