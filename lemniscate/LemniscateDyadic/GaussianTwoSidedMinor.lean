import LemniscateDyadic.GaussianNumerator

noncomputable section

namespace LemniscateDyadic.GaussianProof

open QuadraticPi OAI.PiExponent
open LemniscateDataConstruction LemniscateExponentConditional
open LemniscateAnalyticRowData LemniscateDeterminant MatrixArithmetic
open scoped BigOperators

set_option maxHeartbeats 650000 in
theorem twosided_lower {ν cost : ℝ} (d : ScalarData ν cost)
    (Pq Pp : Finset GaussianInt) (a : GaussianInt → ℝ) (hdisj : Disjoint Pq Pp)
    (hprimes : GaussianPrimeSet (Pq ∪ Pp)) (ha : ∀ b ∈ Pq ∪ Pp, 0 ≤ a b)
    (p q : Fin d.B.m → GaussianInt) (hq : ∀ i, 2 ≤ modulus (q i))
    (haq : ∀ b ∈ Pq, ∀ i, a b * Real.log (modulus (q i)) ≤ valuationWeight b (q i))
    (hap : ∀ b ∈ Pp, ∀ i, a b * Real.log (modulus (q i)) ≤ valuationWeight b (p i))
    (wmin H : ℝ) (hmin : 0 < wmin) (hH : 0 < H) (hwmin : ∀ i, wmin ≤ logWeights (weightProxy q) i)
    (hcardq : (Fintype.card {t : Label d.N (d.B.w0 : ℝ) (logWeights (weightProxy q)) H //
      weight (logWeights (weightProxy q)) (additiveDegree t.2) ≤ (d.P.A : ℝ) * H} : ℝ) ≤
        d.P.eta * rowCount d (weightProxy q) H)
    (hcardp : (Fintype.card {t : NumeratorLabel (d.B.v0 : ℝ) (logWeights (weightProxy q)) H //
      weight (logWeights (weightProxy q)) t.2 ≤ (d.P.A : ℝ) * H} : ℝ) ≤
        d.P.eta * rowCount d (weightProxy q) H)
    (S : ℕ) (sel : Row d (weightProxy q) H → Column d (weightProxy q) H)
    (hdet : (minor d p q S H sel).det ≠ 0) :
    -1 + mean d (weightProxy q) H +
      ((∑ b ∈ Pq, a b) + ∑ b ∈ Pp, a b) *
        ((d.P.A : ℝ) * (1 - d.P.eta) - mean d (weightProxy q) H) -
      (arithmeticError d (weightProxy q) wmin +
        ((d.B.theta : ℝ) + 2 * ((∑ b ∈ Pq, a b) + ∑ b ∈ Pp, a b)) / wmin) ≤
      Real.log ‖(minor d p q S H sel).det‖ / (rowCount d (weightProxy q) H * H) := by
  classical
  let Q := weightProxy q
  let M := rowCount d Q H
  let μ := mean d Q H
  let x := (d.P.A : ℝ) * (1 - d.P.eta)
  let gain (b : GaussianInt) := a b * (x - μ) - 2 * a b / wmin
  let L (b : GaussianInt) := ⌈M * H * gain b / Real.log (modulus b)⌉₊
  have hQ := weightProxy_two_le hq
  have hw0 : 0 < (d.B.w0 : ℝ) := by exact_mod_cast d.B.w0_pos
  have hw (i : Fin d.B.m) : 0 < logWeights Q i := ceil_log_weight_pos (hQ i)
  have hb (b : GaussianInt) (h : b ∈ Pq ∪ Pp) : 1 < modulus b :=
    modulus_one_lt_of_prime (hprimes.1 b h)
  have hround (b : GaussianInt) (hm : b ∈ Pq ∪ Pp) (u : Fin d.B.m → GaussianInt)
      (hu : ∀ i, a b * Real.log (modulus (q i)) ≤ valuationWeight b (u i)) (i : Fin d.B.m) :
      a b * (logWeights Q i - 2) ≤ (multiplicity b (u i) : ℝ) * Real.log (modulus b) :=
    (mul_le_mul_of_nonneg_left (by have := weight_lt_log_add_two q i (hq i); linarith) (ha b hm)).trans (hu i)
  have hdiv (b : GaussianInt) (hm : b ∈ Pq ∪ Pp) :
      b ^ L b ∣ (clearedMinor d S H p q sel).det := by
    rcases Finset.mem_union.mp hm with hq' | hp'
    · choose c hc using fun i => pow_multiplicity_dvd b (q i)
      apply denominator_power_dvd d S H p q c hq b (fun i => multiplicity b (q i))
        (fun i => by simpa only [mul_comm] using hc i) sel (L b)
      exact weighted_assignment_exponent d Q hQ hH hmin hwmin (fun t : Label d.N
        (d.B.w0 : ℝ) (logWeights Q) H => additiveDegree t.2)
        (fun t => (le_add_of_nonneg_left (by positivity)).trans (source_weight_le hw0 hw t.2))
        hcardq b (hb b hm) (a b) (ha b hm) _ (hround b hm q (haq b hq'))
    · choose c hc using fun i => pow_multiplicity_dvd b (p i)
      apply numerator_power_dvd d S H p q c hq b (fun i => multiplicity b (p i))
        (fun i => by simpa only [mul_comm] using hc i) sel (L b)
      exact weighted_assignment_exponent d Q hQ hH hmin hwmin
        (fun t : NumeratorLabel (d.B.v0 : ℝ) (logWeights Q) H => t.2.val)
        (fun t => (mem_realWeightedSimplex hw).1 t.2.property)
        hcardp b (hb b hm) (a b) (ha b hm) _ (hround b hm p (hap b hp'))
  obtain ⟨z, hz⟩ := prime_power_product_dvd (Pq ∪ Pp) L _ hprimes.1 hprimes.2 hdiv
  have hz0 : z ≠ 0 := by
    intro h
    exact cleared_det_ne_zero d S H p q hq sel hdet (by rw [hz, h, mul_zero])
  let U := (∑ b ∈ Pq, a b) + ∑ b ∈ Pp, a b
  have hsum (P : Finset GaussianInt) :
      (∑ b ∈ P, gain b) = (∑ b ∈ P, a b) * (x - μ) - 2 * (∑ b ∈ P, a b) / wmin := by
    unfold gain
    simp only [Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
  have hg : (∑ b ∈ Pq ∪ Pp, gain b) = U * (x - μ) - 2 * U / wmin := by
    rw [Finset.sum_union hdisj, hsum, hsum]
    dsimp only [U]
    ring
  have hclear := lower_of_cleared_norm d p q hq wmin H hmin hH hwmin S sel hdet
    (∑ b ∈ Pq ∪ Pp, gain b) (by
      have hh := congrArg GaussianInt.toComplex hz
      simp only [map_mul, map_prod, map_pow] at hh
      change _ ≤ Real.log ‖GaussianInt.toComplex (clearedMinor d S H p q sel).det‖
      rw [hh, norm_mul, norm_prod]
      have hprod : 0 < ∏ b ∈ Pq ∪ Pp, ‖GaussianInt.toComplex b ^ L b‖ :=
        Finset.prod_pos (fun b hm => by rw [norm_pow]; exact pow_pos (zero_lt_one.trans (hb b hm)) _)
      rw [Real.log_mul hprod.ne' (norm_ne_zero_iff.mpr (GaussianInt.toComplex_eq_zero.not.mpr hz0)),
        Real.log_prod (fun b hm => by rw [norm_pow]; exact (pow_pos (zero_lt_one.trans (hb b hm)) _).ne')]
      simp only [norm_pow, Real.log_pow]
      calc
        _ = ∑ b ∈ Pq ∪ Pp, M * H * gain b := by rw [← Finset.mul_sum, mul_comm]
        _ ≤ ∑ b ∈ Pq ∪ Pp, (L b : ℝ) * Real.log (modulus b) := by
          exact Finset.sum_le_sum fun b hm =>
            (div_le_iff₀ (Real.log_pos (hb b hm))).mp (Nat.le_ceil _)
        _ ≤ _ := le_add_of_nonneg_right (Real.log_nonneg (modulus_one_le hz0)))
  rw [hg] at hclear
  convert hclear using 1
  dsimp only [U, x, μ, Q]
  ring

end LemniscateDyadic.GaussianProof
