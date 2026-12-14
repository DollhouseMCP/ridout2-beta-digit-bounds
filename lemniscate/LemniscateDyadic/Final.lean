import LemniscateDyadic.Analytic
import LemniscateDyadic.Arithmetic
import LemniscateDyadic.Parameters
import LemniscateDyadic.Binary
import LemniscateDyadic.Selection

noncomputable section

namespace LemniscateDyadic

open Filter MeasureTheory QuadraticPi OAI.PiExponent SeparatedWeightPA
open LemniscateDataConstruction LemniscateExponentConditional LemniscateSameMinorBound FinitePrimes
open scoped BigOperators Topology

private theorem exists_base_approximations_above_thresholds
    (base : ℕ) (δ ν : ℝ) (hν : 0 < ν) (m : ℕ) (T : Thresholds m) (X : ℝ)
    (hbad : ∀ Q : ℕ, ∃ (p : ℤ) (q c n : ℕ), Q ≤ q ∧
      1 ≤ c ∧ q = c * base ^ n ∧ (c : ℝ) ≤ (q : ℝ) ^ δ ∧
        |Lemniscate.Omega - (p : ℝ) / q| ≤ (q : ℝ) ^ (-ν)) :
    ∃ (p : Fin m → ℤ) (q c n : Fin m → ℕ),
      (∀ i, 2 ≤ q i ∧ p i ≠ 0 ∧ |Lemniscate.Omega - (p i : ℝ) / q i| ≤ (q i : ℝ) ^ (-ν)) ∧
      (∀ i, 1 ≤ c i ∧ q i = c i * base ^ n i ∧ (c i : ℝ) ≤ (q i : ℝ) ^ δ) ∧
      AboveThresholds T (LemniscateInterpolationMatrix.rationalLogWeights q) ∧
      (∀ i, X < MatrixArithmetic.logWeights q i) := by
  let Good (p : ℤ) (q : ℕ) := p ≠ 0 ∧
    |Lemniscate.Omega - (p : ℝ) / q| ≤ (q : ℝ) ^ (-ν) ∧
    ∃ c n : ℕ, 1 ≤ c ∧ q = c * base ^ n ∧ (c : ℝ) ≤ (q : ℝ) ^ δ
  have ht : Tendsto (fun q : ℝ => q ^ (-ν)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hν
  obtain ⟨r, hr⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds Lemniscate.Omega_pos))
  have hg (Q : ℕ) : ∃ (p : ℤ) (q : ℕ), Q ≤ q ∧ Good p q := by
    obtain ⟨p, q, c, n, hq, hc, hqn, hco, he⟩ := hbad (max Q ⌈r⌉₊)
    have hqr : r ≤ (q : ℝ) := (Nat.le_ceil r).trans (by
      exact_mod_cast (le_max_right _ _).trans hq)
    refine ⟨p, q, (le_max_left _ _).trans hq, ?_, he, c, n, hc, hqn, hco⟩
    intro hp
    simp only [hp, Int.cast_zero, zero_div, sub_zero, abs_of_pos Lemniscate.Omega_pos] at he
    exact (not_lt_of_ge he) (hr q hqr)
  obtain ⟨p, q, hpq, hT, hX⟩ := exists_tuple_above_thresholds m T X Good hg
  choose c n hc using fun i => (hpq i).2.2.2
  exact ⟨p, q, c, n, fun i => ⟨(hpq i).1, (hpq i).2.1, (hpq i).2.2.1⟩, hc, hT, hX⟩

private theorem error_margin {νEff : ℝ} (d : ScalarData νEff fixedCost)
    (ν U : ℝ) (hν : 0 ≤ ν) (hU : 0 ≤ U) :
    ∃ X : ℝ, 0 < X ∧ ∀ (q : Fin d.B.m → ℕ) (wmin : ℝ),
      X ≤ wmin → (∀ i, wmin ≤ MatrixArithmetic.logWeights q i) →
      arithmeticError d q wmin + U / wmin + analyticCost d ν wmin <
        2 * LemniscateParameterMargin.budget d.P := by
  have htheta : 0 < (d.B.theta : ℝ) := by exact_mod_cast d.B.theta_pos
  have hK : (1 : ℝ) ≤ d.B.K := by exact_mod_cast d.B.K_pos
  have hlog : 0 ≤ Real.log (fixedWeightCost * (d.B.K : ℝ)) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le fixedWeightCost_one_le hK)
  let s := (d.B.theta : ℝ) + U + ν + Real.log (fixedWeightCost * (d.B.K : ℝ))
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

private theorem theta_lt_margin {νEff cost : ℝ} (d : ScalarData νEff cost)
    (hνEff : 0 < νEff) : (d.B.theta : ℝ) < (d.P.A : ℝ) * (1 - d.P.eta) := by
  have hg := d.P.gap_pos
  have hθ : (d.B.theta : ℝ) < 1 := by exact_mod_cast d.B.theta_lt_one
  rw [← d.theta_eq] at hg
  apply lt_of_sub_pos
  exact pos_of_mul_pos_left (by linarith only [hg, hθ]) hνEff.le

private theorem minor_bounds_contradiction {ν U x θ μ a c e ρ y : ℝ}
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

/-- The eventual fixed-base bound for written denominators `q = c * base ^ n`.
The boundary case `δ = 1` supplies the unrestricted bound for `ν > 2`. -/
theorem omega_partly_base (base : ℕ) (hb : 2 ≤ base) :
    ∀ (δ ν : ℝ), 0 ≤ δ → δ ≤ 1 → 1 + δ < ν →
      ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q c n : ℕ), Q ≤ q →
        1 ≤ c → q = c * base ^ n → (c : ℝ) ≤ (q : ℝ) ^ δ →
        (q : ℝ) ^ (-ν) <
          |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) - (p : ℝ) / (q : ℝ)| := by
  intro δ ν hδ hδ1 hν
  by_contra! h
  let U := 1 - δ
  have hU : 0 ≤ U := by dsimp [U]; linarith
  have hνpos : 0 < ν := by linarith
  have hνEff : 2 < ν + U := by dsimp [U]; linarith
  have hbad (Q : ℕ) : ∃ (p : ℤ) (q c n : ℕ), Q ≤ q ∧
      1 ≤ c ∧ q = c * base ^ n ∧ (c : ℝ) ≤ (q : ℝ) ^ δ ∧
      |Lemniscate.Omega - (p : ℝ) / q| ≤ (q : ℝ) ^ (-ν) := by
    obtain ⟨p, q, c, n, hq, hc, hqn, hco, herr⟩ := h (max Q 2) (le_max_right _ _)
    exact ⟨p, q, c, n, (le_max_left _ _).trans hq, hc, hqn, hco, herr⟩
  obtain ⟨d, hd⟩ := exists_scalarData (ν + U) fixedCost hνEff fixedCost_nonneg
  obtain ⟨T, hT⟩ := LemniscateUnconditionalMinors.cofinal_minors d.B d.N d.square
  obtain ⟨X, hX, herr⟩ := error_margin d ν U hνpos.le hU
  obtain ⟨p, q, c, n, happ, hcn, hthreshold, hw⟩ :=
    exists_base_approximations_above_thresholds base δ ν hνpos d.B.m T X hbad
  have hq (i : Fin d.B.m) := (happ i).1
  have hp (i : Fin d.B.m) := (happ i).2.1
  obtain ⟨e, he, han⟩ := eventual_analytic_bound ν hνpos.le d p q X hq hX
    (fun i => (hw i).le) (fun i => (happ i).2.2)
  let cost := arithmeticError d q X + U / X + analyticCost d ν X
  let x := (d.P.A : ℝ) * (1 - d.P.eta)
  have hcost := herr q X le_rfl (fun i => (hw i).le)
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
  have hevent := (tendsto_const_nhds.add he : Tendsto (fun H => cost + e H) atTop (𝓝 (cost + 0)))
  have hgapEvent := hevent.eventually (Iio_mem_nhds (by simpa using hgap))
  have hcolEvent := ((tendsto_collisionRate d q hq).sub
    (tendsto_const_nhds.add he : Tendsto (fun H => 1 + cost + e H) atTop (𝓝 (1 + cost + 0)))).eventually
    (Ioi_mem_nhds (show 0 < collisionLimit d - (1 + cost + 0) by linarith))
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    (hgapEvent.and (hcolEvent.and (eventually_cheap_label_card d q hq hd)))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp han
  obtain ⟨H, hH₀, hH, S, hS, selection, _, hdet⟩ :=
    hT p q hp hq hthreshold (1 / (d.B.theta : ℝ)) le_rfl (max ⌈L⌉₊ L₀)
  have hHR : 0 < (H : ℝ) := by exact_mod_cast hH
  have hH' : L ≤ (H : ℝ) := (Nat.le_ceil L).trans (by
    exact_mod_cast (le_max_left _ _).trans hH₀)
  obtain ⟨hgapH, hcolH, hcard⟩ := hL H hH'
  have hupper := hL₀ H ((le_max_right _ _).trans hH₀) S (by exact_mod_cast hS) selection hdet
  have hθ : 0 < (d.B.theta : ℝ) := by exact_mod_cast d.B.theta_pos
  have hN : 0 < d.N := by
    have hh := d.B.K_pos
    rw [d.square] at hh
    exact Nat.pos_of_ne_zero (fun hz => by simp [hz] at hh)
  have hlower := selected_minor_base_lower base hb p q c n hq (fun i => (hcn i).1)
    (fun i => (hcn i).2.1) (fun i => (hcn i).2.2) hδ1 hN
    (by exact_mod_cast d.B.w0_pos) (by exact_mod_cast d.B.v0_pos) hθ
    (one_div_nonneg.mpr hθ.le) hHR d.P.A_pos.le hX (fun i => (hw i).le) hcard selection hdet
  have harith : -1 + U * x + δ * mean d q H - (arithmeticError d q X + U / X) ≤
      Real.log ‖(minor d p q S H selection).det‖ / (rowCount d q H * H) := by
    have heq : arithmeticError d q X + U / X =
        Arithmetic.lcmConstant * (1 / (d.B.theta : ℝ)) * (d.B.m : ℝ) / (d.B.v0 : ℝ) +
          Arithmetic.lcmConstant * ∑ i, 1 / MatrixArithmetic.logWeights q i +
          ((d.B.theta : ℝ) + U) / X := by
      unfold arithmeticError
      ring
    rw [heq]
    simpa only [mean, d.square, minor, rowCount, Row, U, x] using hlower
  obtain ⟨hm0, hm⟩ := mean_bounds d q hq H hHR
  change cost + e H < (ν + U) * (x - (d.B.theta : ℝ)) - (1 - (d.B.theta : ℝ)) at hgapH
  change 0 < collisionRate d q H - (1 + cost + e H) at hcolH
  change _ ≤ analyticCost d ν X + e H + max (-collisionRate d q H) (-ν * (x - mean d q H)) at hupper
  have hmain : -1 + U * x + δ * mean d q H = -1 + mean d q H + U * (x - mean d q H) := by
    dsimp only [U]
    ring
  rw [hmain] at harith
  exact minor_bounds_contradiction hνEff hU (theta_lt_margin d (by linarith)) hm0 hm
    (by simpa only [cost, add_assoc] using hgapH)
    (by dsimp only [cost] at hcolH; linarith only [hcolH]) harith hupper

/-- An unbounded family with fixed lower valuation profiles and this analytic
exponent contradicts the two estimates on a single EPA-selected minor. -/
theorem no_unbounded_twosided_profile (Pq Pp : Finset ℕ) (a : ℕ → ℝ)
    (hdisj : Disjoint Pq Pp) (hprime : ∀ b ∈ Pq ∪ Pp, Nat.Prime b)
    (ha : ∀ b ∈ Pq ∪ Pp, 0 ≤ a b) (ν : ℝ) (hν : 0 ≤ ν)
    (heff : 2 < ν + ((∑ b ∈ Pq, a b) + ∑ b ∈ Pp, a b)) :
    ¬ ∀ Q : ℕ, ∃ (p : ℤ) (q : ℕ), Q ≤ q ∧ p ≠ 0 ∧
      |Lemniscate.Omega - (p : ℝ) / q| ≤ (q : ℝ) ^ (-ν) ∧
      (∀ b ∈ Pq, a b * Real.log (q : ℝ) ≤ valuationWeight b q) ∧
      (∀ b ∈ Pp, a b * Real.log (q : ℝ) ≤ valuationWeight b p.natAbs) := by
  intro hbad
  let Uq := ∑ b ∈ Pq, a b
  let Up := ∑ b ∈ Pp, a b
  let U := Uq + Up
  have hU : 0 ≤ U := add_nonneg
    (Finset.sum_nonneg fun b hb => ha b (Finset.mem_union_left _ hb))
    (Finset.sum_nonneg fun b hb => ha b (Finset.mem_union_right _ hb))
  change 2 < ν + U at heff
  obtain ⟨d, hd, hn⟩ := exists_scalarData_twoSided (ν + U) fixedCost heff fixedCost_nonneg
  obtain ⟨T, hT⟩ := LemniscateUnconditionalMinors.cofinal_minors d.B d.N d.square
  obtain ⟨X, hX, herr⟩ := error_margin d ν U hν hU
  obtain ⟨p, q, hpq, hthreshold, hw⟩ :=
    exists_tuple_above_thresholds d.B.m T X _ hbad
  have hq (i : Fin d.B.m) := (hpq i).1
  have hp (i : Fin d.B.m) := (hpq i).2.1
  obtain ⟨e, he, han⟩ := eventual_analytic_bound ν hν d p q X hq hX
    (fun i => (hw i).le) (fun i => (hpq i).2.2.1)
  let ac := arithmeticError d q X + Uq / X + Up / X
  let an := analyticCost d ν X
  let cost := ac + an
  let x := (d.P.A : ℝ) * (1 - d.P.eta)
  have hcost : cost < 2 * LemniscateParameterMargin.budget d.P := by
    simpa only [cost, ac, an, U, add_div, add_assoc] using herr q X le_rfl (fun i => (hw i).le)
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
  have hevent := (tendsto_const_nhds.add he : Tendsto (fun H => cost + e H) atTop (𝓝 (cost + 0)))
  have hgapEvent := hevent.eventually (Iio_mem_nhds (by simpa using hgap))
  have hcolEvent := ((tendsto_collisionRate d q hq).sub
    (tendsto_const_nhds.add he : Tendsto (fun H => 1 + cost + e H) atTop (𝓝 (1 + cost + 0)))).eventually
    (Ioi_mem_nhds (show 0 < collisionLimit d - (1 + cost + 0) by linarith))
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    (hgapEvent.and (hcolEvent.and ((eventually_cheap_label_card d q hq hd).and
      (eventually_cheap_numerator_label_card d q hq hn))))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp han
  obtain ⟨H, hH₀, hH, S, hS, selection, _, hdet⟩ :=
    hT p q hp hq hthreshold (1 / (d.B.theta : ℝ)) le_rfl (max ⌈L⌉₊ L₀)
  have hHR : 0 < (H : ℝ) := by exact_mod_cast hH
  have hH' : L ≤ (H : ℝ) := (Nat.le_ceil L).trans (by
    exact_mod_cast (le_max_left _ _).trans hH₀)
  obtain ⟨hgapH, hcolH, hcardq, hcardp⟩ := hL H hH'
  have hupper := hL₀ H ((le_max_right _ _).trans hH₀) S (by exact_mod_cast hS) selection hdet
  have hlower := selected_minor_twosided_lower d Pq Pp a hdisj hprime ha p q hq
    (fun b hb i => (hpq i).2.2.2.1 b hb) (fun b hb i => (hpq i).2.2.2.2 b hb)
    X H hX hHR (fun i => (hw i).le) hcardq hcardp S selection hdet
  obtain ⟨hm0, hm⟩ := mean_bounds d q hq H hHR
  change cost + e H < (ν + U) * (x - (d.B.theta : ℝ)) - (1 - (d.B.theta : ℝ)) at hgapH
  change 0 < collisionRate d q H - (1 + cost + e H) at hcolH
  exact minor_bounds_contradiction heff hU (theta_lt_margin d (by linarith)) hm0 hm
    (by exact hgapH) (by dsimp only [cost] at hcolH; linarith only [hcolH])
    hlower hupper

theorem omega_pure_base (base : ℕ) (hb : 2 ≤ base) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℤ,
      (base : ℝ) ^ (-(1 + ε) * (n : ℝ)) <
        |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) - (p : ℝ) / (base : ℝ) ^ n| :=
  Binary.pure_of_partly_base _ base hb (fun δ ν hδ hδ1 =>
    omega_partly_base base hb δ ν hδ hδ1.le)

theorem omega_base_irrationality_exponent (base : ℕ) (hb : 2 ≤ base) :
    sSup {ν : ℝ | 0 < ν ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℤ,
      |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) -
        (p : ℝ) / (base : ℝ) ^ n| < (base : ℝ) ^ (-(n : ℝ) * ν)} = (1 : ℝ) :=
  (Binary.exponents_base _ (base : ℝ) (by exact_mod_cast (by omega : 0 < base))
    (omega_pure_base base hb)).1

theorem omega_base_approximation_exponent (base : ℕ) (hb : 2 ≤ base) :
    sSup {v : ℝ | 0 ≤ v ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℤ,
      |(base : ℝ) ^ n * (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) -
        (p : ℝ)| < (base : ℝ) ^ (-(n : ℝ) * v)} = (0 : ℝ) :=
  (Binary.exponents_base _ (base : ℝ) (by exact_mod_cast (by omega : 0 < base))
    (omega_pure_base base hb)).2

theorem omega_partly_dyadic :
    ∀ (δ ν : ℝ), 0 ≤ δ → δ < 1 → 1 + δ < ν →
      ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q c n : ℕ), Q ≤ q →
        1 ≤ c → q = c * 2 ^ n → (c : ℝ) ≤ (q : ℝ) ^ δ →
        (q : ℝ) ^ (-ν) <
          |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) - (p : ℝ) / (q : ℝ)| :=
  fun δ ν hδ hδ1 => omega_partly_base 2 le_rfl δ ν hδ hδ1.le

theorem omega_pure_dyadic :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℤ,
      (2 : ℝ) ^ (-(1 + ε) * (n : ℝ)) <
        |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) - (p : ℝ) / (2 : ℝ) ^ n| :=
  Binary.pure_of_partly _ omega_partly_dyadic

theorem omega_dyadic_irrationality_exponent :
    sSup {ν : ℝ | 0 < ν ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℤ,
      |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) -
        (p : ℝ) / (2 : ℝ) ^ n| < (2 : ℝ) ^ (-(n : ℝ) * ν)} = (1 : ℝ) :=
  (Binary.exponents _ omega_pure_dyadic).1

theorem omega_dyadic_approximation_exponent :
    sSup {v : ℝ | 0 ≤ v ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℤ,
      |(2 : ℝ) ^ n * (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) -
        (p : ℝ)| < (2 : ℝ) ^ (-(n : ℝ) * v)} = (0 : ℝ) :=
  (Binary.exponents _ omega_pure_dyadic).2

end LemniscateDyadic
