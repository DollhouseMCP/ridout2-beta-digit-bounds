import Ridout2.DigitBlocks

/-! # Boundary cases for the written and digit inequalities -/

namespace Ridout2
open Filter
open scoped Topology

/-- Exact written multiples exist above every cutoff, even for negative rationals. -/
theorem rational_written_multiples {r : ℚ} (hr : r ≠ 0) (Q : ℕ) :
    ∃ p : ℤ, ∃ q : ℕ, Q ≤ q ∧ p ≠ 0 ∧ (r : ℝ) = (p : ℝ) / q := by
  let k := Q + 1
  have hk : 0 < k := Nat.succ_pos Q
  have hkR : (k : ℝ) ≠ 0 := by positivity
  refine ⟨(k : ℤ) * r.num, k * r.den, ?_, ?_, ?_⟩
  · exact (Nat.le_succ Q).trans (Nat.le_mul_of_pos_right k r.den_pos)
  · exact mul_ne_zero (by exact_mod_cast hk.ne') (Rat.num_ne_zero.mpr hr)
  · rw [Rat.cast_def, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
      mul_div_mul_left _ _ hkR]

theorem nonzero_rational_fails {r : ℚ} (hr : r ≠ 0) : ¬ RidoutBound r := by
  intro h
  obtain ⟨Q, _, hb⟩ := h ∅ 1 zero_lt_one
  obtain ⟨p, q, hq, hp, he⟩ := rational_written_multiples hr Q
  have hlt := hb p q hq hp
  rw [he, sub_self, abs_zero] at hlt
  exact (not_lt_of_ge (by positivity)) hlt

/-- Excluding p = 0 has a genuine consequence at x = 0. -/
theorem zero_ridout : RidoutBound 0 := by
  intro S ε hε
  refine ⟨2, le_rfl, fun p q hq hp => ?_⟩
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hy : 0 < |(p : ℝ) / q| := abs_pos.mpr (div_ne_zero (by exact_mod_cast hp)
    (zero_lt_one.trans hq1).ne')
  rw [zero_sub, abs_neg]
  exact (twosided_rhs_le S ε p q hp (by omega)).trans_lt
    (mul_lt_of_lt_one_right hy (Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_neg_of_pos hε)))

theorem rational_ridout_iff (r : ℚ) : RidoutBound r ↔ r = 0 := by
  constructor
  · exact fun h => by_contra fun hr => nonzero_rational_fails hr h
  · rintro rfl
    simpa using zero_ridout

/-- The denominator-only conclusion would also have to allow the exact fraction 0/q. -/
theorem zero_fails_denominator : ¬ DenominatorRidoutBound 0 := by
  intro h
  obtain ⟨Q, _, hb⟩ := h ∅ 1 zero_lt_one
  have hlt := hb Q le_rfl 0
  rw [Int.cast_zero, zero_div, sub_zero, abs_zero] at hlt
  exact (not_lt_of_ge (by positivity)) hlt

/-- At numerator zero, any nonempty set of places kills the product.
The arithmetic inverse is one, so the translation cannot include this input. -/
theorem zero_numerator_pitfall {S : Finset ℕ} (hne : (places S).Nonempty) :
    (∏ l ∈ places S, ‖((0 : ℤ) : ℚ_[l.val])‖) = 0 ∧
      (smoothPart S 0 : ℝ)⁻¹ = 1 := by
  obtain ⟨p, hp⟩ := hne
  exact ⟨Finset.prod_eq_zero hp (by simp), by simp [smoothPart]⟩

/-- Twice the required valuation makes the putative reverse bound false. -/
theorem reversed_norm_fails (p : Nat.Primes) :
    (p.val : ℤ) ∣ (p.val : ℤ) ^ 2 ∧
      ¬ (p.val : ℝ)⁻¹ ≤ ‖(((p.val : ℤ) ^ 2 : ℤ) : ℚ_[p.val])‖ := by
  refine ⟨dvd_pow_self _ (by decide), ?_⟩
  rw [Int.cast_pow, Int.cast_natCast, norm_pow, Padic.norm_p, not_le, sq]
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  exact mul_lt_of_lt_one_right (by positivity) (inv_lt_one_of_one_lt₀ hp)

theorem nonprime_insert {p : ℕ} (hp : ¬p.Prime) (S : Finset ℕ) (n : ℕ) :
    smoothPart (insert p S) n = smoothPart S n := by
  simp [smoothPart, Finset.filter_insert, hp]

/-- The first digit is the one just after the point, with terminating expansion. -/
theorem first_digit_check :
    baseDigit 2 (1 / 2) 0 = 1 ∧ baseDigit 2 (1 / 2) 1 = 0 := by
  norm_num [baseDigit]

/-- The exponent-one lower bound fails at every power, even arbitrarily far out. -/
theorem exponent_one_obstruction (x : ℝ) {b : ℕ} (hb : 2 ≤ b) :
    ¬ ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℤ,
      ((b : ℝ) ^ n) ^ (-(1 : ℝ)) < |x - (p : ℝ) / (b : ℝ) ^ n| := by
  rintro ⟨N, h⟩
  have hbR : 0 < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  exact (h N le_rfl _).not_ge (floor_approx_one x (pow_pos hbR N)).le

/-- An arbitrary common multiplier supplies two separate smooth factors. -/
theorem common_multiplier (S : Finset ℕ) {k q : ℕ} {p : ℤ}
    (hk : 0 < k) (hq : 0 < q) (hp : p ≠ 0) (ε : ℝ) :
    (smoothPart S ((k : ℤ) * p).natAbs : ℝ) * smoothPart S (k * q) *
        ((k * q : ℕ) : ℝ) ^ (-(2 + ε)) =
      ((smoothPart S k : ℝ) ^ 2 * (k : ℝ) ^ (-(2 + ε))) *
        ((smoothPart S p.natAbs : ℝ) * smoothPart S q * (q : ℝ) ^ (-(2 + ε))) := by
  rw [Int.natAbs_mul, Int.natAbs_natCast,
    smoothPart_mul _ hk.ne' (Int.natAbs_pos.mpr hp).ne', smoothPart_mul _ hk.ne' hq.ne']
  push_cast
  rw [Real.mul_rpow (Nat.cast_nonneg k) (Nat.cast_nonneg q)]
  ring

theorem common_multiplier_le_one (S : Finset ℕ) {k : ℕ} (hk : 0 < k)
    {ε : ℝ} (hε : 0 < ε) :
    (smoothPart S k : ℝ) ^ 2 * (k : ℝ) ^ (-(2 + ε)) ≤ 1 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : (smoothPart S k : ℝ) ≤ k := by exact_mod_cast smoothPart_le S hk
  rw [Real.rpow_neg hkR.le, Real.rpow_add hkR, Real.rpow_two, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity), one_mul]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2).trans
    (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow hk1 hε.le))

/-- Even unbounded radices can have full cofactor share. -/
theorem missing_cofactor_limit {b : ℕ → ℕ} (hb : ∀ i, 2 ≤ b i)
    {S : Finset ℕ} (h : ∀ n, smoothPart S (mixedRadixProd b n) = 1) :
    ¬ SmallCofactor b S := by
  intro hc
  unfold SmallCofactor at hc
  obtain ⟨n, hn, hlt⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (hc.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))).exists
  have hlog := Real.log_pos (by exact_mod_cast hn.trans_lt (mixedRadixProd_large hb n) :
    (1 : ℝ) < mixedRadixProd b n)
  simp [cofactor, h, div_self hlog.ne'] at hlt

/-- Radices 3, 5, 7, … grow unboundedly, but none carries any 2-part. -/
theorem unbounded_radices_check : ¬ SmallCofactor (fun i => 2 * i + 3) {2} := by
  apply missing_cofactor_limit (fun i => by omega)
  intro n
  have hcop : (mixedRadixProd (fun i => 2 * i + 3) n).Coprime 2 := by
    induction n with
    | zero => simp [mixedRadixProd]
    | succ n ih =>
      rw [mixedRadixProd_succ]
      exact ih.mul_left (Nat.coprime_two_right.mpr ⟨n + 1, by omega⟩)
  exact smoothPart_eq_one_of_disjoint (by
    simpa only [Nat.prime_two.primeFactors] using hcop.disjoint_primeFactors)

end Ridout2
