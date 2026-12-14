import QuadraticPi.LemniscateUnconditionalMinors

namespace LemniscateDyadic.SiegelLandau

open QuadraticPi OAI OAI.PiExponent SeparatedWeightPA PAWeightGeometry

/-- Rational form of the geometric separation factor. -/
def separation (B : BaseData) (s : ℚ) : ℚ :=
  LemniscateComparisonConstant.constant B s *
    (max 1 (max B.v0 (1 / B.theta) / min B.w0 1)) ^ (B.m + 1)

theorem separation_cast (B : BaseData) (s : ℚ) :
    (separation B s : ℝ) = PiExponentApprox.weightSeparationFactor B.m
      (LemniscateComparisonConstant.constant B s) B.w0 B.v0 B.theta := by
  simp [separation, PiExponentApprox.weightSeparationFactor, Rat.cast_max, Rat.cast_min]

/-- The numerical witnesses are supplied before the centers and the cofinal cutoff. -/
theorem packet_at_explicit_thresholds (B : BaseData) (s D : ℚ) (hs : 0 < s)
    (hD : separation B s ≤ D)
    (hvol : (1 + 3 * s) ^ (B.m + 1) * (B.K * (B.w0 / B.v0) * B.theta ^ B.m) < 1)
    (hfib : (1 + 3 * s) ^ B.m * (B.K * B.theta ^ B.m) < 1)
    (hratio : (1 + s) * B.theta < 1)
    (w : Fin B.m → ℚ) (hw : AboveThresholds (successiveThresholds B.m D) w) :
    ∃ d : ℕ, 0 < d ∧
      ∀ c : Fin B.K → Fin B.m → ℂ, CoordinatewiseDistinct c →
        ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → d ∣ H →
          Function.Surjective (LemniscateInterpolation.packetMap B w c H) := by
  have hDr : PiExponentApprox.weightSeparationFactor B.m
      (LemniscateComparisonConstant.constant B s) B.w0 B.v0 B.theta ≤ (D : ℝ) := by
    rw [← separation_cast]
    exact_mod_cast hD
  let data : LemniscateWeightGeometry.NumericData B w
      (LemniscateComparisonConstant.constant B) := {
    sigma := s
    sigma_pos := hs
    weights_pos := hw.1
    volume := by
      simp only [mul_div_assoc, mul_assoc, product_ratio B w hw.1]
      have h := (Rat.cast_lt (K := ℝ)).mpr hvol
      push_cast at h
      nlinarith only [h]
    fibre_volume := by
      simp only [mul_div_assoc, mul_assoc, fibre_product_ratio B w hw.1]
      have h := (Rat.cast_lt (K := ℝ)).mpr hfib
      push_cast at h
      nlinarith only [h]
    separated := LemniscateWeightGeometry.separated_products_for_constant B _ D
      (LemniscateComparisonConstant.constant_pos B s hs) hDr w hw
    derivative_margin := LemniscateGrowthBudget.strict_growth_contact_margin
      s B.w0 B.v0 hs B.w0_pos B.v0_pos
    coordinate_ratio := by
      intro i
      simp only [degreeWeights, jetWeights, Fin.cases_succ, Rat.cast_div]
      have hθ : 0 < (B.theta : ℝ) := by exact_mod_cast B.theta_pos
      have hi : 0 < (w i : ℝ) := by exact_mod_cast hw.1 i
      have hr : (1 + (s : ℝ)) * (B.theta : ℝ) < 1 := by exact_mod_cast hratio
      apply (lt_div_iff₀ hθ).mpr
      linear_combination (w i : ℝ) * (sub_pos.mpr hr)  }
  let scale := LemniscateFixedJetScale.chooseScale B w data.weights_pos
  refine ⟨scale.radius, scale.radius_pos, fun c hc => ?_⟩
  exact LemniscateGlobalInterpolation.actual_eventual_packetMap_of_ample
    B w data.weights_pos scale c hc
    (LemniscateGlobalInterpolation.actual_blowupBundle_ample B w data scale c hc)

open LemniscateInterpolationMatrix

/-- Arbitrarily large usable cutoffs for a tuple at the explicit thresholds. -/
theorem cofinal_minors_at_thresholds (B : BaseData) (N : ℕ) (hK : B.K = N ^ 2)
    (s D : ℚ) (hs : 0 < s) (hsep : separation B s ≤ D)
    (hvol : (1 + 3 * s) ^ (B.m + 1) * (B.K * (B.w0 / B.v0) * B.theta ^ B.m) < 1)
    (hfib : (1 + 3 * s) ^ B.m * (B.K * B.theta ^ B.m) < 1)
    (hratio : (1 + s) * B.theta < 1) :
      ∀ (p : Fin B.m → ℤ) (q : Fin B.m → ℕ),
        (∀ i, p i ≠ 0) → (∀ i, 2 ≤ q i) →
        SeparatedWeightPA.AboveThresholds (successiveThresholds B.m D) (rationalLogWeights q) →
        ∀ F : ℝ, 1 / (B.theta : ℝ) ≤ F →
          ∀ L : ℕ, ∃ H : ℕ, L ≤ H ∧ 0 < H ∧
            ∃ S : ℕ, (H : ℚ) ≤ (S : ℚ) * B.v0 ∧
              ∃ selection : LemniscateDeterminant.Row N (B.v0 : ℝ) (B.theta : ℝ)
                  (MatrixArithmetic.logWeights q) (H : ℝ) →
                  LemniscateDeterminant.Column (B.w0 : ℝ)
                    (MatrixArithmetic.logWeights q) (H : ℝ),
                Function.Injective selection ∧
                  (LemniscateDeterminant.selectedMinor N S (B.w0 : ℝ) (B.v0 : ℝ)
                    (B.theta : ℝ) F (H : ℝ) p q selection).det ≠ 0 := by
  intro p q hp hq hw F hF L
  obtain ⟨D, hD, hc⟩ := packet_at_explicit_thresholds B s D hs hsep hvol hfib hratio _ hw
  obtain ⟨H0, hH0⟩ := hc (centersForEPA B N hK p q)
    (centersForEPA_distinct B N hK p q hp (fun i => by have := hq i; omega))
  obtain ⟨H, hLH, hHH, hdiv⟩ := SeparatedWeightPA.exists_large_multiple D H0 (max L 1) hD
  let S : ℕ := ⌈(H : ℚ) / B.v0⌉₊
  have hS : (H : ℚ) ≤ (S : ℚ) * B.v0 :=
    (div_le_iff₀ B.v0_pos).mp (Nat.le_ceil _)
  have hsurj := matrix_surjective_of_epa_packet B N S H F hK p q hq hS
    (localLogOrders_weight_bound B q hq F hF) (hH0 H hHH hdiv)
  obtain ⟨selection, hinj, hdet⟩ := LemniscateDeterminant.exists_selectedMinor_of_surjective
    N S (B.w0 : ℝ) (B.v0 : ℝ) (B.theta : ℝ) F (H : ℝ) p q hsurj
  refine ⟨H, (le_max_left L 1).trans hLH, ?_, S, hS, selection, hinj, hdet⟩
  exact lt_of_lt_of_le (by decide : 0 < 1) ((le_max_right L 1).trans hLH)

end LemniscateDyadic.SiegelLandau
