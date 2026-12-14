import LemniscateDyadic.GaussianAnalytic
import LemniscateDyadic.GaussianMinor
import LemniscateDyadic.Parameters
import LemniscateDyadic.Selection

noncomputable section

namespace LemniscateDyadic

open Filter MeasureTheory QuadraticPi OAI.PiExponent SeparatedWeightPA
open LemniscateDataConstruction LemniscateExponentConditional LemniscateSameMinorBound
open scoped BigOperators Topology

namespace GaussianProof

theorem select_tuple (m : ℕ) (T : Thresholds m) (X : ℝ)
    (Good : GaussianInt → GaussianInt → Prop)
    (hgood : ∀ Y : ℝ, ∃ (p q : GaussianInt), Y ≤ modulus q ∧ Good p q) :
    ∃ (p q : Fin m → GaussianInt),
      (∀ i, 2 ≤ modulus (q i) ∧ Good (p i) (q i)) ∧
      AboveThresholds T (LemniscateInterpolationMatrix.rationalLogWeights (weightProxy q)) ∧
      (∀ i, X < MatrixArithmetic.logWeights (weightProxy q) i) := by
  let Witness (_ : ℤ) (Q : ℕ) := ∃ (p q : GaussianInt), 2 ≤ modulus q ∧
    ⌈modulus q⌉₊ = Q ∧ Good p q
  have hW (Q : ℕ) : ∃ (p : ℤ) (q : ℕ), Q ≤ q ∧ Witness p q := by
    obtain ⟨p, q, hq, hgood⟩ := hgood (max 2 (Q : ℝ))
    refine ⟨0, ⌈modulus q⌉₊, ?_, p, q, (le_max_left _ _).trans hq, rfl, hgood⟩
    exact_mod_cast ((le_max_right _ _).trans hq).trans (Nat.le_ceil _)
  obtain ⟨_, Q, h, hT, hX⟩ := exists_tuple_above_thresholds m T X Witness hW
  choose p q hq he hg using fun i => (h i).2
  have hQ : weightProxy q = Q := funext he
  refine ⟨p, q, fun i => ⟨hq i, hg i⟩, ?_, ?_⟩
  · rw [hQ]
    exact hT
  · rw [hQ]
    exact hX

theorem error_margin {νEff : ℝ} (d : ScalarData νEff fixedCost)
    (ν U : ℝ) (hν : 0 ≤ ν) (hU : 0 ≤ U) :
    ∃ X : ℝ, 0 < X ∧ ∀ (q : Fin d.B.m → ℕ) (wmin : ℝ),
      X ≤ wmin → (∀ i, wmin ≤ MatrixArithmetic.logWeights q i) →
      arithmeticError d q wmin + ((d.B.theta : ℝ) + 2 * U) / wmin + analyticCost d (2 * ν) wmin <
        2 * LemniscateParameterMargin.budget d.P := by
  have htheta : 0 < (d.B.theta : ℝ) := by exact_mod_cast d.B.theta_pos
  have hK : (1 : ℝ) ≤ d.B.K := by exact_mod_cast d.B.K_pos
  have hlog : 0 ≤ Real.log (fixedWeightCost * (d.B.K : ℝ)) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le fixedWeightCost_one_le hK)
  let s := 2 * (d.B.theta : ℝ) + 2 * U + 2 * ν + Real.log (fixedWeightCost * (d.B.K : ℝ))
  have hs : 0 ≤ s := by dsimp [s]; linarith
  obtain ⟨X, hX, hb⟩ := exists_uniform_weight_error_margin d.B.m Arithmetic.lcmConstant s
    (LemniscateParameterMargin.budget d.P) Arithmetic.lcmConstant_pos hs
    (LemniscateParameterMargin.budget_pos d.P)
  refine ⟨X + 1, by linarith, fun q wmin hwmin hw => ?_⟩
  have hsmall := hb wmin (MatrixArithmetic.logWeights q) (by linarith) hw
  have hinitial := d.initial_margin
  calc
    _ = (((Arithmetic.lcmConstant / (d.B.theta : ℝ)) * (d.B.m : ℝ) + Real.log 2) /
          (d.B.v0 : ℝ) + fixedCost * (d.B.K : ℝ) / (d.B.w0 : ℝ)) +
        (Arithmetic.lcmConstant * ∑ i, 1 / MatrixArithmetic.logWeights q i) + s / wmin := by
      unfold arithmeticError analyticCost
      dsimp only [s]
      ring
    _ < _ := by linarith only [hinitial, hsmall]

theorem theta_lt_margin {νEff cost : ℝ} (d : ScalarData νEff cost)
    (hνEff : 0 < νEff) : (d.B.theta : ℝ) < (d.P.A : ℝ) * (1 - d.P.eta) := by
  have hg := d.P.gap_pos
  have hθ : (d.B.theta : ℝ) < 1 := by exact_mod_cast d.B.theta_lt_one
  rw [← d.theta_eq] at hg
  apply lt_of_sub_pos
  exact pos_of_mul_pos_left (by linarith only [hg, hθ]) hνEff.le

theorem minor_bounds_contradiction {ν U x θ μ a c e ρ y : ℝ}
    (hνU : 2 < ν + U) (hU : 0 ≤ U) (hx : θ < x) (hm0 : 0 ≤ μ) (hm : μ ≤ θ)
    (hgap : a + c + e < (ν + U) * (x - θ) - (1 - θ))
    (hcol : 1 + (a + c + e) < ρ)
    (hlower : -1 + μ + U * (x - μ) - a ≤ y)
    (hupper : y ≤ c + e + max (-ρ) (-ν * (x - μ))) : False := by
  rcases le_total (-ρ) (-ν * (x - μ)) with hh | hh
  · rw [max_eq_right hh] at hupper
    have hmean := mul_nonneg (show 0 ≤ ν + U - 1 by linarith) (sub_nonneg.mpr hm)
    have hbranch : (ν + U) * (x - θ) - (1 - θ) ≤
        -1 + μ + U * (x - μ) + ν * (x - μ) := by
      calc
        _ = -1 + μ + U * (x - μ) + ν * (x - μ) - (ν + U - 1) * (θ - μ) := by ring
        _ ≤ _ := sub_le_self _ hmean
    linarith only [hgap, hbranch, hlower, hupper]
  · rw [max_eq_left hh] at hupper
    have hmain : -1 ≤ -1 + μ + U * (x - μ) := by
      have hmul := mul_nonneg hU (sub_nonneg.mpr (hm.trans hx.le))
      linarith only [hm0, hmul]
    linarith only [hupper, hlower, hcol, hmain]

end GaussianProof

open GaussianProof

set_option maxHeartbeats 700000 in
/-- The fixed-base bound for Gaussian denominators with a bounded cofactor. -/
theorem omega_gaussian_partly_base (base : GaussianInt) (hb : 1 < ‖(base : ℂ)‖) :
    ∀ (δ ν : ℝ), 0 ≤ δ → δ ≤ 1 → 1 + δ < ν →
      ∃ Q : ℝ, 2 ≤ Q ∧ ∀ (p q c : GaussianInt) (n : ℕ), Q ≤ ‖(q : ℂ)‖ →
        q = c * base ^ n → ‖(c : ℂ)‖ ≤ ‖(q : ℂ)‖ ^ δ →
        ‖(q : ℂ)‖ ^ (-ν) < ‖((2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) : ℝ) : ℂ) -
          (p : ℂ) / (q : ℂ)‖ := by
  intro δ ν hδ hδ1 hν
  by_contra! h
  let U := 1 - δ
  have hU : 0 ≤ U := by dsimp [U]; linarith
  have hνpos : 0 < ν := by linarith
  have hνEff : 2 < ν + U := by dsimp [U]; linarith
  let Good (p q : GaussianInt) := p ≠ 0 ∧
    ‖(Lemniscate.Omega : ℂ) - (p : ℂ) / (q : ℂ)‖ ≤ modulus q ^ (-ν) ∧
    ∃ (c : GaussianInt) (n : ℕ), q = c * base ^ n ∧ modulus c ≤ modulus q ^ δ
  have ht : Tendsto (fun y : ℝ => y ^ (-ν)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hνpos
  obtain ⟨r, hr⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds Lemniscate.Omega_pos))
  have hgood (Y : ℝ) : ∃ p q : GaussianInt, Y ≤ modulus q ∧ Good p q := by
    obtain ⟨p, q, c, n, hq, hqn, hco, he⟩ := h (max 2 (max Y r)) (le_max_left _ _)
    have hh := (le_max_right 2 (max Y r)).trans hq
    refine ⟨p, q, (le_max_left Y r).trans hh, ?_, he, c, n, hqn, hco⟩
    intro hp
    simp only [hp, GaussianInt.toComplex_zero, zero_div, sub_zero, Complex.norm_real,
      Real.norm_eq_abs] at he
    change |Lemniscate.Omega| ≤ _ at he
    rw [abs_of_pos Lemniscate.Omega_pos] at he
    exact (not_lt_of_ge he) (hr _ ((le_max_right Y r).trans hh))
  obtain ⟨d, hd⟩ := exists_scalarData (ν + U) fixedCost hνEff fixedCost_nonneg
  obtain ⟨T, hT⟩ := cofinal_minors d.B d.N d.square
  obtain ⟨X, hX, herr⟩ := error_margin d ν U hνpos.le hU
  obtain ⟨p, q, happ, hthreshold, hw⟩ := select_tuple d.B.m T X Good hgood
  have hq (i : Fin d.B.m) := (happ i).1
  have hp (i : Fin d.B.m) := (happ i).2.1
  choose c n hqn hco using fun i => (happ i).2.2.2
  let Q := weightProxy q
  have hQ := weightProxy_two_le hq
  have hn (i : Fin d.B.m) :
      U * Real.log (modulus (q i)) ≤ (n i : ℝ) * Real.log (modulus base) := by
    have hqpos : 0 < modulus (q i) := by have := hq i; linarith
    have hc : c i ≠ 0 := by
      intro hz
      have hqi := hq i
      norm_num [hqn i, hz, modulus, GaussianInt.toComplex_zero] at hqi
    have hcpos : 0 < modulus (c i) :=
      norm_pos_iff.mpr (GaussianInt.toComplex_eq_zero.not.mpr hc)
    have hbpos : 0 < modulus base := zero_lt_one.trans hb
    have hcl := Real.log_le_log hcpos (hco i)
    rw [Real.log_rpow hqpos] at hcl
    have he : Real.log (modulus (q i)) =
        Real.log (modulus (c i)) + (n i : ℝ) * Real.log (modulus base) := by
      conv_lhs => rw [hqn i]
      change Real.log ‖GaussianInt.toComplex (c i * base ^ n i)‖ = _
      rw [map_mul, map_pow, norm_mul, norm_pow, Real.log_mul hcpos.ne'
        (pow_pos hbpos _).ne', Real.log_pow]
    dsimp only [U]
    linarith only [he, hcl]
  let e := LemniscateAnalyticRemainder.remainder d Q
  let cost := arithmeticError d Q X + ((d.B.theta : ℝ) + 2 * U) / X + analyticCost d (2 * ν) X
  let x := (d.P.A : ℝ) * (1 - d.P.eta)
  have hcost := herr Q X le_rfl (fun i => (hw i).le)
  change cost < 2 * LemniscateParameterMargin.budget d.P at hcost
  have hgap : cost < (ν + U) * (x - (d.B.theta : ℝ)) - (1 - (d.B.theta : ℝ)) := by
    rw [d.theta_eq]
    change cost < LemniscateParameterMargin.gap d.P
    linarith [LemniscateParameterMargin.budget_pos d.P,
      LemniscateParameterMargin.four_budget_le_gap d.P]
  have hcollision : 1 + cost < collisionLimit d := by
    have hb : LemniscateParameterMargin.budget d.P ≤ 1 / 4 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hcol := d.collision_margin
    change 3 < collisionLimit d at hcol
    linarith
  have he := LemniscateAnalyticRemainder.tendsto_remainder d Q hQ
  have hevent := (tendsto_const_nhds.add he : Tendsto (fun H => cost + e H) atTop (𝓝 (cost + 0)))
  have hgapEvent := hevent.eventually (Iio_mem_nhds (by simpa using hgap))
  have hcolEvent := ((tendsto_collisionRate d Q hQ).sub
    (tendsto_const_nhds.add he : Tendsto (fun H => 1 + cost + e H) atTop (𝓝 (1 + cost + 0)))).eventually
    (Ioi_mem_nhds (show 0 < collisionLimit d - (1 + cost + 0) by linarith))
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hgapEvent.and (hcolEvent.and (eventually_cheap_label_card d Q hQ hd)))
  obtain ⟨H, hLH, hH, S, hS, sel, _, hdet⟩ :=
    hT p q hp hq hthreshold (1 / (d.B.theta : ℝ)) le_rfl ⌈L⌉₊
  have hHR : 0 < (H : ℝ) := by exact_mod_cast hH
  have hLH' : L ≤ (H : ℝ) := (Nat.le_ceil L).trans (by exact_mod_cast hLH)
  obtain ⟨hgapH, hcolH, hcard⟩ := hL H hLH'
  have hupper := analytic_bound ν hνpos.le d p q X hq hX (fun i => (hw i).le)
    (fun i => (happ i).2.2.1) H hHR S sel hdet (norm_transport d p q hq H S hS sel)
  have hlower := denominator_lower d p q c base hb n hqn hq U X H hU hX hHR
    (fun i => (hw i).le) hn hcard S sel hdet
  obtain ⟨hm0, hm⟩ := mean_bounds d Q hQ H hHR
  change cost + e H < (ν + U) * (x - (d.B.theta : ℝ)) - (1 - (d.B.theta : ℝ)) at hgapH
  change 0 < collisionRate d Q H - (1 + cost + e H) at hcolH
  apply minor_bounds_contradiction (U := U) (x := x) (μ := mean d Q H)
    (a := arithmeticError d Q X + ((d.B.theta : ℝ) + 2 * U) / X)
    (c := analyticCost d (2 * ν) X) (e := e H)
    (ρ := collisionRate d Q H) hνEff hU (theta_lt_margin d (by linarith)) hm0 hm
    hgapH (by linarith only [hcolH]) _ hupper
  convert hlower using 1
  dsimp only [x, Q]
  ring

theorem omega_gaussian_pure_base (base : GaussianInt) (hb : 1 < ‖(base : ℂ)‖)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : GaussianInt,
      ‖(base : ℂ)‖ ^ (-(1 + ε) * (n : ℝ)) <
        ‖((2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) : ℝ) : ℂ) -
          (p : ℂ) / ((base : ℂ) ^ n)‖ := by
  obtain ⟨Q, _, hQ⟩ := omega_gaussian_partly_base base hb 0 (1 + ε) le_rfl (by norm_num) (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hb).eventually_ge_atTop Q)
  refine ⟨N, fun n hn p => ?_⟩
  have hn' : Q ≤ modulus (base ^ n) := by
    change Q ≤ ‖GaussianInt.toComplex (base ^ n)‖
    simpa only [map_pow, norm_pow] using hN n hn
  have h := hQ p (base ^ n) 1 n hn' (one_mul _).symm
    (by rw [GaussianInt.toComplex_one, norm_one, Real.rpow_zero])
  change ‖GaussianInt.toComplex (base ^ n)‖ ^ (-(1 + ε)) < _ at h
  rw [map_pow, norm_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg (base : ℂ)), mul_comm (n : ℝ)] at h
  simpa only [GaussianInt.toComplex.map_pow] using h

theorem omega_gaussian_base_2_add_I (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : GaussianInt,
      (5 : ℝ) ^ (-(1 + ε) * (n : ℝ) / 2) <
        ‖((2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) : ℝ) : ℂ) -
          (p : ℂ) / ((2 + Complex.I) ^ n)‖ := by
  have hb := modulus_one_lt_of_prime twoAddI_prime
  obtain ⟨N, hN⟩ := omega_gaussian_pure_base gaussianTwoAddI hb ε hε
  refine ⟨N, fun n hn p => ?_⟩
  have h := hN n hn p
  rw [twoAddI_modulus, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)] at h
  have hc : (gaussianTwoAddI : ℂ) = 2 + Complex.I := by
    norm_num [gaussianTwoAddI, GaussianInt.toComplex_def']
  rw [hc] at h
  convert h using 1
  congr 1
  ring

end LemniscateDyadic
