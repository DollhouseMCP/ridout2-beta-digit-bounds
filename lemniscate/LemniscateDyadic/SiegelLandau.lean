import LemniscateDyadic.Arithmetic
import LemniscateDyadic.SiegelLandauParameters
import LemniscateDyadic.SiegelLandauAnalytic

noncomputable section

namespace LemniscateDyadic.SiegelLandau

open Filter MeasureTheory QuadraticPi OAI OAI.PiExponent SeparatedWeightPA PAWeightGeometry
open LemniscateDataConstruction LemniscateExponentConditional LemniscateAnalyticRemainder
open LemniscateInterpolationMatrix LemniscateSquareParameters
open scoped BigOperators Topology

private theorem incompatible_minor_bounds {ν U x θ μ a c e ρ y : ℝ}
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

theorem minWeight_pos (ε : ℚ) : 0 < minWeight ε := by
  unfold minWeight
  omega

private theorem finite_cost_margin {ε : ℚ} (he : 0 < ε)
    (ν U : ℝ) (hνU : ν + U ≤ 3)
    (q : Fin (tupleLength ε) → ℕ)
    (hw : ∀ i, (minWeight ε : ℝ) ≤ MatrixArithmetic.logWeights q i) :
    arithmeticError (scalarData he) q (minWeight ε) + U / (minWeight ε) +
      boundedAnalyticCost (scalarData he) ν (minWeight ε) <
        2 * LemniscateParameterMargin.budget (parameters he) := by
  let d := scalarData he
  let m := tupleLength ε
  let t : ℝ := step ε
  let X : ℝ := minWeight ε
  have hX : 0 < X := Nat.cast_pos.mpr (minWeight_pos ε)
  have ht : 0 < t := Rat.cast_pos.mpr (step_pos he)
  have hK : (d.B.K : ℝ) ≤ (2 : ℝ)^m := by
    change (((gridSide ε)^2 : ℕ) : ℝ) ≤ (2 : ℝ)^m
    rw [(gridWeight_cast he).2.2]
    exact (squareDimensionK_le _ d.P.C_pos.le _).trans (pow_le_pow_left₀ d.P.C_pos.le
      (by change (gridRate (step ε) : ℝ) ≤ 2; exact gridRate_cast_le_two he) _)
  have hlogK := Real.log_le_log (show 0 < (d.B.K : ℝ) by exact_mod_cast d.B.K_pos) hK
  rw [Real.log_pow] at hlogK
  have hlog₂ := Real.log_two_lt_d9
  have hlog : Real.log (256 * (d.B.K : ℝ)) ≤ (m : ℝ) + 8 := by
    rw [Real.log_mul (by norm_num) (by exact_mod_cast (show d.B.K ≠ 0 by have := d.B.K_pos; omega)),
      show (256 : ℝ) = 2^8 by norm_num, Real.log_pow]
    have hh := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith) (Nat.cast_nonneg m)
    norm_num
    linarith
  have hsum : ∑ i, 1 / MatrixArithmetic.logWeights q i ≤ (m : ℝ) / X := by
    calc
      _ ≤ ∑ _i : Fin m, 1 / X := Finset.sum_le_sum fun i _ =>
        one_div_le_one_div_of_le hX (hw i)
      _ = _ := by simp [div_eq_mul_inv]
  have hc : Arithmetic.lcmConstant * (∑ i, 1 / MatrixArithmetic.logWeights q i) ≤ 6 * ((m : ℝ) / X) :=
    mul_le_mul lcm_bound hsum (Finset.sum_nonneg fun i _ => one_div_nonneg.mpr (hX.le.trans (hw i)))
      (by norm_num)
  have hθ : (d.B.theta : ℝ) ≤ 1 := by exact_mod_cast d.B.theta_lt_one.le
  have hminQ := Nat.le_ceil ((8 * (m : ℚ) + 16) / (step ε)^2)
  have hminR := (Rat.cast_le (K := ℝ)).mpr hminQ
  simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat,
    Rat.cast_natCast] at hminR
  have hmin : (8 * (m : ℝ) + 16) / t^2 < X := by
    change _ < ((⌈(8*(m : ℚ)+16)/(step ε)^2⌉₊ + 1 : ℕ) : ℝ)
    dsimp [t]
    push_cast
    linarith only [hminR]
  have hrem : 6 * ((m : ℝ) / X) + ((d.B.theta : ℝ) + U + ν +
      Real.log (256 * (d.B.K : ℝ))) / X < t^2 := by
    rw [← mul_div_assoc, ← add_div]
    apply (div_lt_iff₀ hX).2
    have hh := (div_lt_iff₀ (pow_pos ht _)).mp hmin
    linarith only [hh,hθ,hνU,hlog,(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hb : t^2 ≤ LemniscateParameterMargin.budget d.P := parameter_budget he
  have hi := d.initial_margin
  change _ < 2 * LemniscateParameterMargin.budget d.P
  unfold arithmeticError boundedAnalyticCost
  simp only [add_div] at hrem
  simp only [div_eq_mul_inv, one_mul] at hi hc hrem ⊢
  linarith only [hi, hb, hc, hrem]

theorem no_tuple_of_minor_lower {ε : ℚ} (he : 0 < ε)
    (ν U : ℝ) (hν : 0 ≤ ν) (hU : 0 ≤ U)
    (heff : 2 + ((min ε 1 : ℚ) : ℝ) ≤ ν + U) (hνU : ν + U ≤ 3)
    (p : Fin (tupleLength ε) → ℤ) (q : Fin (tupleLength ε) → ℕ)
    (hp : ∀ i, p i ≠ 0) (hq : ∀ i, 2 ≤ q i)
    (hthreshold : AboveThresholds (successiveThresholds (tupleLength ε) (separationParameter he))
      (rationalLogWeights q))
    (hw : ∀ i, (minWeight ε : ℝ) ≤ MatrixArithmetic.logWeights q i)
    (herr : ∀ i, |Lemniscate.Omega - (p i : ℝ) / q i| ≤ (q i : ℝ)^(-ν))
    (hlower :
      let d := scalarData he
      ∀ᶠ H : ℝ in atTop, ∀ (J S : ℕ), (J : ℝ) = H → (H : ℝ) ≤ (S : ℝ) * d.B.v0 →
      ∀ selection : Row d q H → Column d q H, (minor d p q S H selection).det ≠ 0 →
        -1 + mean d q H + U * ((d.P.A : ℝ) * (1 - d.P.eta) - mean d q H) -
          (arithmeticError d q (minWeight ε) + U / (minWeight ε)) ≤
            Real.log ‖(minor d p q S H selection).det‖ / (rowCount d q H * H)) : False := by
  let d := scalarData he
  let X : ℝ := minWeight ε
  let x := (d.P.A : ℝ) * (1 - d.P.eta)
  let cost := arithmeticError d q X + U / X + boundedAnalyticCost d ν X
  have hX : 0 < X := Nat.cast_pos.mpr (minWeight_pos ε)
  have hcost : cost < 2 * LemniscateParameterMargin.budget d.P :=
    finite_cost_margin he ν U hνU q hw
  have hθ : 0 < (d.B.theta : ℝ) := by exact_mod_cast d.B.theta_pos
  have hθ1 : (d.B.theta : ℝ) < 1 := by exact_mod_cast d.B.theta_lt_one
  have heffPos : 0 < 2 + ((min ε 1 : ℚ) : ℝ) := by
    have hh : 0 < ((min ε 1 : ℚ) : ℝ) := Rat.cast_pos.mpr (lt_min he (by norm_num))
    linarith
  have hpg := d.P.gap_pos
  change 0 < (2 + ((min ε 1 : ℚ) : ℝ)) * (x - (d.B.theta : ℝ)) - (1 - (d.B.theta : ℝ)) at hpg
  have hx : (d.B.theta : ℝ) < x := by
    apply lt_of_sub_pos
    exact pos_of_mul_pos_left (by linarith only [hpg,hθ1]) heffPos.le
  have hgap : cost < (ν + U) * (x - (d.B.theta : ℝ)) - (1 - (d.B.theta : ℝ)) := by
    have hb := LemniscateParameterMargin.four_budget_le_gap d.P
    change 4 * LemniscateParameterMargin.budget d.P ≤
      (2 + ((min ε 1 : ℚ) : ℝ)) * (x - (d.B.theta : ℝ)) - (1 - (d.B.theta : ℝ)) at hb
    linarith only [hcost, hb, LemniscateParameterMargin.budget_pos d.P,
      mul_le_mul_of_nonneg_right heff (sub_nonneg.mpr hx.le)]
  have hcollision : 1 + cost < collisionLimit d := by
    have hb : LemniscateParameterMargin.budget d.P ≤ 1 / 4 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hcol := d.collision_margin
    change 3 < collisionLimit d at hcol
    linarith
  have hevent := (tendsto_const_nhds.add (tendsto_remainder d q hq) :
    Tendsto (fun H => cost + remainder d q H) atTop (𝓝 (cost + 0)))
  have hgapEvent := hevent.eventually (Iio_mem_nhds (by simpa using hgap))
  have hcolEvent := ((tendsto_collisionRate d q hq).sub
    (tendsto_const_nhds.add hevent)).eventually
    (Ioi_mem_nhds (show 0 < collisionLimit d - (1 + (cost + 0)) by linarith))
  obtain ⟨L,hL⟩ := eventually_atTop.mp (hgapEvent.and (hcolEvent.and hlower))
  obtain ⟨hs,hv,hf,hr⟩ := explicit_volume_margins he
  obtain ⟨H,hHL,hH,S,hS,selection,_,hdet⟩ :=
    cofinal_minors_at_thresholds d.B d.N d.square (sigma ε) (separationParameter he) hs
      (separation_le_parameter he) hv hf hr p q hp hq hthreshold _ le_rfl ⌈L⌉₊
  have hHr : 0 < (H : ℝ) := by exact_mod_cast hH
  have hSr : (H : ℝ) ≤ (S : ℝ) * d.B.v0 := by exact_mod_cast hS
  obtain ⟨hg,hc,hl⟩ := hL H ((Nat.le_ceil L).trans (by exact_mod_cast hHL))
  obtain ⟨hm0,hm⟩ := mean_bounds d q hq H hHr
  have hu := analytic_bound ν hν d p q X hq hX hw herr H hH S hSr selection hdet
  change cost + remainder d q H < _ at hg
  change 0 < collisionRate d q H - (1 + (cost + remainder d q H)) at hc
  have hE : 2 < ν + U := by
    have ht : 0 < ((min ε 1 : ℚ) : ℝ) := Rat.cast_pos.mpr (lt_min he (by norm_num))
    linarith
  exact incompatible_minor_bounds hE hU hx hm0 hm
    (by simpa only [cost, add_assoc] using hg)
    (by simpa only [cost, add_assoc] using sub_pos.mp hc)
    (hl H S rfl hSr selection hdet) hu

end LemniscateDyadic.SiegelLandau

namespace LemniscateDyadic

open MeasureTheory QuadraticPi OAI.PiExponent SeparatedWeightPA PAWeightGeometry
open SiegelLandau LemniscateInterpolationMatrix LemniscateExponentConditional LemniscateDataConstruction
open scoped Topology

/-- No separated tuple of the indicated explicit length meets the partly-smooth
error bound on every written denominator. -/
theorem omega_siegel_landau_partly_base_explicit (b : ℕ) (hb : 2 ≤ b)
    (δ ν : ℚ) (hδ : 0 ≤ δ) (hδ₁ : δ < 1) (hν : 1 + δ < ν) :
    let ε := ν - 1 - δ
    let hε : 0 < ε := by dsimp only [ε]; linarith
    ¬ ∃ (p : Fin (tupleLength ε) → ℤ) (q c n : Fin (tupleLength ε) → ℕ),
      Function.Injective (fun i => (p i : ℝ) / (q i : ℝ)) ∧
      AboveThresholds (successiveThresholds (tupleLength ε) (separationParameter hε))
        (rationalLogWeights q) ∧
      (∀ i, 2 ≤ q i ∧ (minWeight ε : ℝ) ≤ Real.log (q i : ℝ)) ∧
      (∀ i, 1 ≤ c i ∧ q i = c i * b ^ n i ∧ (c i : ℝ) ≤ (q i : ℝ) ^ (δ : ℝ)) ∧
      (∀ i, |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) - (p i : ℝ) / (q i : ℝ)| ≤
        (q i : ℝ) ^ (-(ν : ℝ))) := by
  dsimp only
  rintro ⟨p,q,c,n,_,hT,hq,hcn,he⟩
  let ε := ν - 1 - δ
  have hε : 0 < ε := by dsimp [ε]; linarith
  let d := scalarData hε
  let U : ℝ := 1 - (δ : ℝ)
  let u : ℝ := 1 + (δ : ℝ) + ((min ε 1 : ℚ) : ℝ)
  have hsum : u + U = 2 + ((min ε 1 : ℚ) : ℝ) := by dsimp [u,U]; ring
  have hδR : (0 : ℝ) ≤ δ := Rat.cast_nonneg.mpr hδ
  have hδ₁R : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ₁.le
  have hεR : (0 : ℝ) < ((min ε 1 : ℚ) : ℝ) := Rat.cast_pos.mpr (lt_min hε (by norm_num))
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have huν : u ≤ (ν : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr (min_le_left ε 1)
    simp only [ε, Rat.cast_sub, Rat.cast_one] at h
    dsimp [u]
    linarith
  have hsum₁ : u + U ≤ 3 := by
    rw [hsum]
    have h : ((min ε 1 : ℚ) : ℝ) ≤ 1 := by exact_mod_cast min_le_right ε 1
    linarith
  have hq₂ (i) : 2 ≤ q i := (hq i).1
  have hlog (i) : (minWeight ε : ℝ) ≤ MatrixArithmetic.logWeights q i :=
    (hq i).2.trans (Nat.le_ceil _)
  have hp (i) : p i ≠ 0 := by
    intro hi
    have h := he i
    change |Lemniscate.Omega - (p i : ℝ) / (q i : ℝ)| ≤ _ at h
    simp only [hi, Int.cast_zero, zero_div, sub_zero, abs_of_pos Lemniscate.Omega_pos] at h
    have hνR : 0 ≤ (ν : ℝ) := hu.trans huν
    have hqr : (1 : ℝ) ≤ q i := by exact_mod_cast (show 1 ≤ q i by have := hq₂ i; omega)
    have hr := Real.rpow_le_one_of_one_le_of_nonpos hqr (neg_nonpos.mpr hνR)
    linarith [period_bounds.1, h.trans hr]
  have herror (i) : |Lemniscate.Omega - (p i : ℝ) / (q i : ℝ)| ≤ (q i : ℝ)^(-u) := by
    have hqr : (1 : ℝ) ≤ q i := by exact_mod_cast (show 1 ≤ q i by have := hq₂ i; omega)
    exact (he i).trans (Real.rpow_le_rpow_of_exponent_le hqr (neg_le_neg huν))
  apply no_tuple_of_minor_lower hε u U hu (by dsimp [U]; linarith) hsum.ge hsum₁
    p q hp hq₂ hT hlog herror
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    eventually_cheap_label_card d q hq₂ (label_margins hε).1] with H hH hcard
  intro _J S _hJ _ selection hdet
  have hN : 0 < d.N := by
    have hh := d.B.K_pos
    rw [d.square] at hh
    exact Nat.pos_of_ne_zero (fun hz => by simp [hz] at hh)
  have hθ : 0 < (d.B.theta : ℝ) := by exact_mod_cast d.B.theta_pos
  have hmin : 0 < (minWeight ε : ℝ) := Nat.cast_pos.mpr (minWeight_pos ε)
  have h := selected_minor_base_lower b hb p q c n hq₂ (fun i => (hcn i).1)
    (fun i => (hcn i).2.1) (fun i => (hcn i).2.2) hδ₁R hN
    (by exact_mod_cast d.B.w0_pos) (by exact_mod_cast d.B.v0_pos) hθ
    (one_div_nonneg.mpr hθ.le) hH d.P.A_pos.le hmin hlog hcard selection hdet
  have hEq : -1 + mean d q H + U * ((d.P.A : ℝ) * (1 - d.P.eta) - mean d q H) =
      -1 + U * ((d.P.A : ℝ) * (1 - d.P.eta)) + (δ : ℝ) * mean d q H := by
    dsimp only [U]
    ring
  rw [hEq]
  have herrEq : arithmeticError d q (minWeight ε) + U / (minWeight ε) =
      Arithmetic.lcmConstant * (1 / (d.B.theta : ℝ)) * (d.B.m : ℝ) / (d.B.v0 : ℝ) +
        Arithmetic.lcmConstant * ∑ i, 1 / MatrixArithmetic.logWeights q i +
        ((d.B.theta : ℝ) + U) / (minWeight ε) := by
    unfold LemniscateDataConstruction.arithmeticError
    ring
  rw [herrEq]
  simpa only [mean, d.square, minor, rowCount, Row, U] using h

private theorem benchmark_length : tupleLength (1 : ℚ) = 14411518807585587200002 := by
  decide +kernel

private theorem benchmark_weight : minWeight (1 : ℚ) = 1888946593147858085478924289 := by
  decide +kernel

private theorem benchmark_separation :
    separationParameter (show (0 : ℚ) < 1 by norm_num) =
      separationPower 3323069989462289682263898752418367458508801344 := by
  have h : (2 * tupleLength (1 : ℚ) + 20) * (8 * tupleLength (1 : ℚ) + 40) =
      3323069989462289682263898752418367458508801344 := by decide +kernel
  exact (separationParameter_eq _).trans (congrArg separationPower h)

/-- Dyadic benchmark at exponent two. The separation parameter and the minimum
written denominator are given as exact integer powers. -/
theorem omega_siegel_landau_dyadic_benchmark :
    ¬ ∃ (p : Fin 14411518807585587200002 → ℤ) (n : Fin 14411518807585587200002 → ℕ),
      Function.Injective (fun i => (p i : ℝ) / ((2 : ℕ) ^ n i : ℕ)) ∧
      AboveThresholds
        (successiveThresholds 14411518807585587200002
          (separationPower 3323069989462289682263898752418367458508801344))
        (rationalLogWeights (fun i => 2 ^ n i)) ∧
      (∀ i, (2 : ℕ) ^ 3777893186295716170957848578 ≤ 2 ^ n i) ∧
      (∀ i, |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t^4)) -
        (p i : ℝ) / ((2 : ℕ)^n i : ℕ)| ≤ (((2 : ℕ)^n i : ℕ) : ℝ)^(-(2 : ℝ))) := by
  have hmain := omega_siegel_landau_partly_base_explicit 2 (by decide) 0 2
    (by norm_num) (by norm_num) (by norm_num)
  have hε : (2 - 1 - 0 : ℚ) = 1 := by norm_num
  dsimp only at hmain
  have hL : tupleLength (2 - 1 - 0 : ℚ) = 14411518807585587200002 := by
    rw [hε, benchmark_length]
  rw [hL] at hmain
  simp only [hε, benchmark_separation, benchmark_weight, Rat.cast_zero,
    Rat.cast_ofNat, Real.rpow_zero] at hmain
  rintro ⟨p,n,hinj,hT,hmin,herr⟩
  apply hmain
  refine ⟨p, (fun i => 2 ^ n i), (fun _ => 1), n, hinj, hT, ?_, ?_, herr⟩
  · intro i
    have hlow : (3777893186295716170957848578 : ℕ) ≤ n i := by
      exact (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp (hmin i)
    have hpos : 0 < n i := lt_of_lt_of_le (by decide) hlow
    have hnR : (3777893186295716170957848578 : ℝ) ≤ n i := by exact_mod_cast hlow
    constructor
    · simpa using pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (show 1 ≤ n i by omega)
    · rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      have hlog : (1/2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h := mul_le_mul hnR hlog.le (by norm_num : (0 : ℝ) ≤ (1/2)) (Nat.cast_nonneg _)
      change (1888946593147858085478924289 : ℝ) ≤ (n i : ℝ) * Real.log 2
      norm_num at h
      exact h
  · intro i
    simp

end LemniscateDyadic
