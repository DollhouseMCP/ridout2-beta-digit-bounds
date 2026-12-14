import LemniscateDyadic.TwoSided

/-! Rational changes of scale in the denominator and two-sided Ridout bounds. -/

namespace LemniscateDyadic

open MeasureTheory QuadraticPi FinitePrimes
open scoped BigOperators

private theorem smoothPart_mono_set {S T : Finset ℕ} (h : S ⊆ T) (q : ℕ) :
    smoothPart S q ≤ smoothPart T q := by
  rw [smoothPart_eq_prod, smoothPart_eq_prod]
  exact Finset.prod_le_prod_of_subset_of_one_le h (fun r _ _ => by
    by_cases hr : Nat.Prime r
    · exact Nat.one_le_pow _ _ hr.pos
    · simp [Nat.factorization_eq_zero_of_not_prime q hr])

private theorem smoothPart_le_scaled {S T : Finset ℕ} (h : S ⊆ T)
    {m q : ℕ} (hm : m ≠ 0) (hq : q ≠ 0) :
    smoothPart S q ≤ smoothPart T (m * q) := by
  rw [smoothPart_mul T hm hq]
  exact (smoothPart_mono_set h q).trans (Nat.le_mul_of_pos_left _ (smoothPart_pos T m))

-- The loss from multiplying a denominator by a fixed integer is absorbed by half the exponent.
private theorem scaled_power {m : ℕ} (hm : 0 < m) {C k ε : ℝ}
    (hC : 0 < C) (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → 0 < q →
      (q : ℝ) ^ (-(k + ε)) ≤ C * ((m * q : ℕ) : ℝ) ^ (-(k + ε / 2)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨Q, hQ⟩ := eventually_small_negative_power (half_pos hε)
    (mul_pos hC (Real.rpow_pos_of_pos hmR (-(k + ε / 2))))
  refine ⟨Q, fun q hq hq0 => ?_⟩
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  rw [Nat.cast_mul, Real.mul_rpow hmR.le hqR.le, ← mul_assoc]
  rw [show -(k + ε) = -(ε / 2) + -(k + ε / 2) by ring, Real.rpow_add hqR]
  exact mul_le_mul_of_nonneg_right (hQ q hq).le (Real.rpow_nonneg hqR.le _)

private theorem signed_scale_error (x : ℝ) {a : ℤ} (ha : a ≠ 0)
    {d q : ℕ} (hd : 0 < d) (hq : 0 < q) (z : ℤ) :
    |(a : ℝ) / d * x - (z : ℝ) / ((d : ℝ) * q)| =
      ((a.natAbs : ℝ) / d) * |x - ((a.sign * z : ℤ) : ℝ) / ((a.natAbs * q : ℕ) : ℝ)| := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have haR : (0 : ℝ) < a.natAbs := by exact_mod_cast Int.natAbs_pos.mpr ha
  have hs : (a : ℝ) * (a.sign : ℝ) = (a.natAbs : ℝ) := by
    rw [mul_comm, ← Int.cast_mul, Int.sign_mul_self_eq_natAbs, Int.cast_natCast]
  have hf : (a : ℝ) / d * (((a.sign * z : ℤ) : ℝ) / ((a.natAbs * q : ℕ) : ℝ)) =
      (z : ℝ) / ((d : ℝ) * q) := by
    push_cast
    calc
      _ = ((a : ℝ) * (a.sign : ℝ)) * (z : ℝ) / ((d : ℝ) * (a.natAbs : ℝ) * q) := by ring
      _ = _ := by rw [hs]; field_simp [hdR.ne', hqR.ne', haR.ne']
  calc
    _ = |((a : ℝ) / d) * (x - ((a.sign * z : ℤ) : ℝ) / ((a.natAbs * q : ℕ) : ℝ))| := by
      rw [mul_sub, hf]
    _ = _ := by rw [abs_mul, abs_div, abs_of_pos hdR, Nat.cast_natAbs, Int.cast_abs]

private theorem rat_scale_error (x : ℝ) (u : ℚ) (ha : u.num ≠ 0) (p : ℤ)
    {q : ℕ} (hq : 0 < q) :
    |(u : ℝ) * x - (p : ℝ) / q| =
      ((u.num.natAbs : ℝ) / u.den) *
        |x - ((u.num.sign * ((u.den : ℤ) * p) : ℤ) : ℝ) / ((u.num.natAbs * q : ℕ) : ℝ)| := by
  have h := signed_scale_error x ha u.pos hq ((u.den : ℤ) * p)
  rw [← Rat.cast_def] at h
  have hdR : (u.den : ℝ) ≠ 0 := by exact_mod_cast u.pos.ne'
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hc : (((u.den : ℤ) * p : ℤ) : ℝ) / ((u.den : ℝ) * q) = (p : ℝ) / q := by
    push_cast
    field_simp [hdR, hqR]
  rwa [hc] at h

private theorem affine_denominator_bound (u : ℚ) (hu : u ≠ 0) (v : ℚ) :
    DenominatorRidoutBound ((u : ℝ) * Lemniscate.Omega + v) := by
  intro S ε hε
  let a : ℤ := u.num * (v.den : ℤ)
  let d : ℕ := u.den * v.den
  have ha : a ≠ 0 := mul_ne_zero (by simpa using hu) (by exact_mod_cast v.pos.ne')
  have hd : 0 < d := mul_pos u.pos v.pos
  have hm := Int.natAbs_pos.mpr ha
  have hmR : (0 : ℝ) < a.natAbs := by exact_mod_cast hm
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let C : ℝ := (a.natAbs : ℝ) / d
  have hC : 0 < C := div_pos hmR hdR
  let T := S ∪ a.natAbs.primeFactors
  obtain ⟨Q₀, hQ₀, hbound⟩ := omega_partly_smooth_finite_S T (ε / 2) (half_pos hε)
  obtain ⟨Q₁, hQ₁⟩ := scaled_power hm (k := 2) hC hε
  refine ⟨max Q₀ Q₁, hQ₀.trans (le_max_left _ _), fun q hq p => ?_⟩
  have hqQ : Q₀ ≤ q := (le_max_left _ _).trans hq
  have hq0 : 0 < q := zero_lt_two.trans_le (hQ₀.trans hqQ)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have huD : (u : ℝ) = (a : ℝ) / d := by
    rw [Rat.cast_def]
    dsimp [a, d]
    push_cast
    have h : (v.den : ℝ) ≠ 0 := by exact_mod_cast v.pos.ne'
    field_simp
  let z : ℤ := (d : ℤ) * p - (v.num * (u.den : ℤ)) * (q : ℤ)
  have hz : (v : ℝ) - (p : ℝ) / q = - (z : ℝ) / ((d : ℝ) * q) := by
    rw [Rat.cast_def]
    dsimp [z, d]
    push_cast
    have hvR : (v.den : ℝ) ≠ 0 := by exact_mod_cast v.pos.ne'
    have huR : (u.den : ℝ) ≠ 0 := by exact_mod_cast u.pos.ne'
    field_simp [hqR.ne']
    ring
  have he : |(u : ℝ) * Lemniscate.Omega + v - (p : ℝ) / q| =
      C * |Lemniscate.Omega - ((a.sign * z : ℤ) : ℝ) / ((a.natAbs * q : ℕ) : ℝ)| := by
    rw [add_sub_assoc, hz, huD, neg_div, ← sub_eq_add_neg]
    exact signed_scale_error _ ha hd hq0 z
  have hlow := hbound (a.natAbs * q) (hqQ.trans (Nat.le_mul_of_pos_left _ hm)) (a.sign * z)
  rw [← smoothPart_eq_prod] at hlow
  rw [he]
  calc
    _ ≤ (smoothPart S q : ℝ) * (C * ((a.natAbs * q : ℕ) : ℝ) ^ (-(2 + ε / 2))) :=
      mul_le_mul_of_nonneg_left (hQ₁ q ((le_max_right _ _).trans hq) hq0) (Nat.cast_nonneg _)
    _ ≤ C * ((smoothPart T (a.natAbs * q) : ℝ) *
        ((a.natAbs * q : ℕ) : ℝ) ^ (-(2 + ε / 2))) := by
      rw [mul_left_comm C]
      gcongr
      exact_mod_cast smoothPart_le_scaled Finset.subset_union_left hm.ne' hq0.ne'
    _ < _ := mul_lt_mul_of_pos_left hlow hC

/-- Denominator Ridout for every nonconstant rational affine image and every written fraction. -/
theorem omega_affine_partly_smooth_finite_S (u : ℚ) (hu : u ≠ 0) (v : ℚ)
    (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → ∀ p : ℤ,
      ((∏ r ∈ S, r ^ q.factorization r : ℕ) : ℝ) * (q : ℝ) ^ (-(2 + ε)) <
        |(u : ℝ) * (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) +
          v - (p : ℝ) / q| := by
  simpa only [smoothPart_eq_prod, Lemniscate.Omega, Lemniscate.integrand] using affine_denominator_bound u hu v S ε hε

theorem omega_affine_pure_smooth_finite_S (u : ℚ) (hu : u ≠ 0) (v : ℚ)
    (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → q.primeFactors ⊆ S → ∀ p : ℤ,
      (q : ℝ) ^ (-(1 + ε)) <
        |(u : ℝ) * (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) +
          v - (p : ℝ) / q| := by
  obtain ⟨Q, hQ2, hQ⟩ := affine_denominator_bound u hu v S ε hε
  refine ⟨Q, hQ2, fun q hq hS p => ?_⟩
  have hq0 := zero_lt_two.trans_le (hQ2.trans hq)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have h := hQ q hq p
  rw [smoothPart_eq_self_of_primeFactors_subset hq0 hS] at h
  have he : (q : ℝ) * (q : ℝ) ^ (-(2 + ε)) = (q : ℝ) ^ (-(1 + ε)) := by
    nth_rw 1 [← Real.rpow_one (q : ℝ)]
    rw [← Real.rpow_add hqR]
    congr 1
    ring
  rw [he] at h
  simpa only [Lemniscate.Omega, Lemniscate.integrand] using h

theorem Internal.partly_base_of_denominator_bound {x : ℝ} (hridout : DenominatorRidoutBound x)
    (b : ℕ) (hb : 2 ≤ b) :
    ∀ (δ ν : ℝ), 0 ≤ δ → δ ≤ 1 → 1 + δ < ν →
      ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q c n : ℕ), Q ≤ q →
        1 ≤ c → q = c * b ^ n → (c : ℝ) ≤ (q : ℝ) ^ δ →
        (q : ℝ) ^ (-ν) < |x - (p : ℝ) / q| := by
  intro δ ν _ _ hν
  let ε := ν - (1 + δ)
  have hε : 0 < ε := sub_pos.mpr hν
  obtain ⟨Q, hQ2, hQ⟩ := hridout b.primeFactors ε hε
  refine ⟨Q, hQ2, fun p q c n hq hc hqn hco => ?_⟩
  have hb0 := zero_lt_two.trans_le hb
  have hqR : (0 : ℝ) < q := by exact_mod_cast (zero_lt_two.trans_le (hQ2.trans hq))
  have hbn : smoothPart b.primeFactors (b ^ n) = b ^ n := by
    apply smoothPart_eq_self_of_primeFactors_subset (pow_pos hb0 _)
    cases n with
    | zero => simp
    | succ n => rw [Nat.primeFactors_pow_succ]
  have hs : (q : ℝ) ≤ (smoothPart b.primeFactors q : ℝ) * (q : ℝ) ^ δ := by
    calc
      (q : ℝ) = (b : ℝ) ^ n * c := by rw [hqn, Nat.cast_mul, Nat.cast_pow, mul_comm]
      _ ≤ (smoothPart b.primeFactors q : ℝ) * (q : ℝ) ^ δ := by
        gcongr
        exact_mod_cast (show b ^ n ≤ smoothPart b.primeFactors q by
          rw [hqn, smoothPart_mul _ (by omega : c ≠ 0) (pow_ne_zero _ hb0.ne'), hbn]
          exact Nat.le_mul_of_pos_left _ (smoothPart_pos _ _))
  have hs' : (q : ℝ) ^ (1 - δ) ≤ (smoothPart b.primeFactors q : ℝ) := by
    rw [Real.rpow_sub hqR, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos hqR _)]
    exact hs
  calc
    _ = (q : ℝ) ^ (1 - δ) * (q : ℝ) ^ (-(2 + ε)) := by
      rw [← Real.rpow_add hqR]
      congr 1
      dsimp [ε]
      ring
    _ ≤ (smoothPart b.primeFactors q : ℝ) * (q : ℝ) ^ (-(2 + ε)) :=
      mul_le_mul_of_nonneg_right hs' (Real.rpow_nonneg hqR.le _)
    _ < _ := hQ q hq p

theorem omega_affine_partly_base (u : ℚ) (hu : u ≠ 0) (v : ℚ)
    (b : ℕ) (hb : 2 ≤ b) :
    ∀ (δ ν : ℝ), 0 ≤ δ → δ ≤ 1 → 1 + δ < ν →
      ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q c n : ℕ), Q ≤ q →
        1 ≤ c → q = c * b ^ n → (c : ℝ) ≤ (q : ℝ) ^ δ →
        (q : ℝ) ^ (-ν) <
          |(u : ℝ) * (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) +
            v - (p : ℝ) / q| :=
  Internal.partly_base_of_denominator_bound (affine_denominator_bound u hu v) b hb

theorem omega_affine_pure_base (u : ℚ) (hu : u ≠ 0) (v : ℚ)
    (b : ℕ) (hb : 2 ≤ b) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℤ,
      (b : ℝ) ^ (-(1 + ε) * (n : ℝ)) <
        |(u : ℝ) * (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) +
          v - (p : ℝ) / (b : ℝ) ^ n| := by
  apply Binary.pure_of_partly_base _ b hb
  intro δ ν hδ hδ1 hν
  exact omega_affine_partly_base u hu v b hb δ ν hδ hδ1.le hν

theorem omega_mul_rat_twosided_ridout_nonzero (u : ℚ) (hu : u ≠ 0)
    (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 →
      ((∏ r ∈ S, r ^ p.natAbs.factorization r : ℕ) : ℝ) *
        ((∏ r ∈ S, r ^ q.factorization r : ℕ) : ℝ) * (q : ℝ) ^ (-(2 + ε)) <
        |(u : ℝ) * (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) - (p : ℝ) / q| := by
  have ha : u.num ≠ 0 := by simpa using hu
  have hm := Int.natAbs_pos.mpr ha
  let C : ℝ := (u.num.natAbs : ℝ) / u.den
  have hC : 0 < C := div_pos (by exact_mod_cast hm) (by exact_mod_cast u.pos)
  let T := S ∪ (u.num.natAbs.primeFactors ∪ u.den.primeFactors)
  have hST : S ⊆ T := Finset.subset_union_left
  obtain ⟨Q₀, hQ₀, hbound⟩ := omega_twosided_ridout_nonzero T (ε / 2) (half_pos hε)
  obtain ⟨Q₁, hQ₁⟩ := scaled_power hm (k := 2) hC hε
  refine ⟨max Q₀ Q₁, hQ₀.trans (le_max_left _ _), fun p q hq hp => ?_⟩
  have hqQ : Q₀ ≤ q := (le_max_left _ _).trans hq
  have hq0 : 0 < q := zero_lt_two.trans_le (hQ₀.trans hqQ)
  let p' := u.num.sign * ((u.den : ℤ) * p)
  have hpabs : p'.natAbs = u.den * p.natAbs := by
    simp [p', Int.natAbs_mul, Int.natAbs_sign_of_ne_zero ha]
  have hp' : p' ≠ 0 := Int.natAbs_pos.mp (by rw [hpabs]; exact mul_pos u.pos (Int.natAbs_pos.mpr hp))
  have h := hbound p' (u.num.natAbs * q) (hqQ.trans (Nat.le_mul_of_pos_left _ hm)) hp'
  simp only [← smoothPart_eq_prod] at h ⊢
  change _ < |(u : ℝ) * Lemniscate.Omega - (p : ℝ) / q|
  rw [rat_scale_error Lemniscate.Omega u ha p hq0]
  calc
    _ ≤ (smoothPart S p.natAbs : ℝ) * (smoothPart S q : ℝ) *
        (C * ((u.num.natAbs * q : ℕ) : ℝ) ^ (-(2 + ε / 2))) :=
      mul_le_mul_of_nonneg_left (hQ₁ q ((le_max_right _ _).trans hq) hq0) (by positivity)
    _ ≤ C * ((smoothPart T p'.natAbs : ℝ) *
        (smoothPart T (u.num.natAbs * q) : ℝ) *
        ((u.num.natAbs * q : ℕ) : ℝ) ^ (-(2 + ε / 2))) := by
      rw [← mul_assoc, mul_comm (_ * _) C, mul_assoc]
      gcongr
      · rw [hpabs]
        exact_mod_cast smoothPart_le_scaled hST u.pos.ne' (Int.natAbs_pos.mpr hp).ne'
      · exact_mod_cast smoothPart_le_scaled hST hm.ne' hq0.ne'
    _ < _ := mul_lt_mul_of_pos_left h hC

theorem omega_mul_rat_twosided_ridout_reduced (u : ℚ) (hu : u ≠ 0)
    (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 → Nat.Coprime p.natAbs q →
      ((∏ r ∈ S, r ^ p.natAbs.factorization r : ℕ) : ℝ) *
        ((∏ r ∈ S, r ^ q.factorization r : ℕ) : ℝ) * (q : ℝ) ^ (-(2 + ε)) <
        |(u : ℝ) * (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) - (p : ℝ) / q| := by
  obtain ⟨Q, hQ2, hQ⟩ := omega_mul_rat_twosided_ridout_nonzero u hu S ε hε
  exact ⟨Q, hQ2, fun p q hq hp _ => hQ p q hq hp⟩

theorem omega_mul_rat_S_unit_ridout (u : ℚ) (hu : u ≠ 0)
    (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 →
      p.natAbs.primeFactors ⊆ S → q.primeFactors ⊆ S →
      (q : ℝ) ^ (-ε) <
        |(u : ℝ) * (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) - (p : ℝ) / q| := by
  have ha : u.num ≠ 0 := by simpa using hu
  have hm := Int.natAbs_pos.mpr ha
  let C : ℝ := (u.num.natAbs : ℝ) / u.den
  have hC : 0 < C := div_pos (by exact_mod_cast hm) (by exact_mod_cast u.pos)
  let T := S ∪ (u.num.natAbs.primeFactors ∪ u.den.primeFactors)
  obtain ⟨Q₀, hQ₀, hbound⟩ := omega_S_unit_ridout T (ε / 2) (half_pos hε)
  obtain ⟨Q₁, hQ₁⟩ := scaled_power hm (k := 0) hC hε
  refine ⟨max Q₀ Q₁, hQ₀.trans (le_max_left _ _), fun p q hq hp hps hqs => ?_⟩
  have hqQ : Q₀ ≤ q := (le_max_left _ _).trans hq
  have hq0 : 0 < q := zero_lt_two.trans_le (hQ₀.trans hqQ)
  let p' := u.num.sign * ((u.den : ℤ) * p)
  have hpabs : p'.natAbs = u.den * p.natAbs := by
    simp [p', Int.natAbs_mul, Int.natAbs_sign_of_ne_zero ha]
  have hp' : p' ≠ 0 := Int.natAbs_pos.mp (by rw [hpabs]; exact mul_pos u.pos (Int.natAbs_pos.mpr hp))
  have hp'T : p'.natAbs.primeFactors ⊆ T := by
    rw [hpabs, Nat.primeFactors_mul u.pos.ne' (Int.natAbs_pos.mpr hp).ne']
    exact Finset.union_subset ((Finset.subset_union_right).trans Finset.subset_union_right)
      (hps.trans Finset.subset_union_left)
  have hq'T : (u.num.natAbs * q).primeFactors ⊆ T := by
    rw [Nat.primeFactors_mul hm.ne' hq0.ne']
    exact Finset.union_subset ((Finset.subset_union_left).trans Finset.subset_union_right)
      (hqs.trans Finset.subset_union_left)
  change _ < |(u : ℝ) * Lemniscate.Omega - (p : ℝ) / q|
  rw [rat_scale_error Lemniscate.Omega u ha p hq0]
  calc
    _ ≤ C * ((u.num.natAbs * q : ℕ) : ℝ) ^ (-(ε / 2)) := by
      simpa only [zero_add] using hQ₁ q ((le_max_right _ _).trans hq) hq0
    _ < _ := mul_lt_mul_of_pos_left
      (hbound p' (u.num.natAbs * q) (hqQ.trans (Nat.le_mul_of_pos_left _ hm)) hp' hp'T hq'T) hC

/-- The half-period satisfies the same two-sided bound with unreduced fractions allowed. -/
theorem omega_half_twosided_ridout (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 →
      ((∏ r ∈ S, r ^ p.natAbs.factorization r : ℕ) : ℝ) *
        ((∏ r ∈ S, r ^ q.factorization r : ℕ) : ℝ) * (q : ℝ) ^ (-(2 + ε)) <
        |(∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) - (p : ℝ) / q| := by
  have h := omega_mul_rat_twosided_ridout_nonzero (1 / 2) (by norm_num) S ε hε
  have he (x : ℝ) : (((1 / 2 : ℚ) : ℝ) * (2 * x)) = x := by push_cast; ring
  simpa only [he] using h

end LemniscateDyadic
