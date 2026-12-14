import LemniscateDyadic.QuadraticHeight
import QuadraticPi.LemniscateAnalyticRowData
import QuadraticPi.LemniscateLogJetDeterminant
import QuadraticPi.LemniscateActualMinorTransport
import QuadraticPi.LemniscateUnconditionalMinors

/-! LeVeque–Roth over the real quadratic field of discriminant 8.
The exponent is in relative height. In absolute Weil height the same
inequality uses exponent 4 plus an arbitrarily small positive margin.

If the row count is M, the cutoff is H, and the mean weighted row order
divided by H is μ, the supported total grade has weighted cost at most
M H (1 - μ). The displaced determinant gives saving M H ν (A (1 - η) - μ)
or the collision bound. The scalar construction writes θ = 1 - δ,
A = 1 - b δ with 1/2 < b < 1 - 1/ν. Thus the ratio (1 - θ)/(A - θ)
is 1/(1 - b), and the positive margin survives the loss from η. -/

/-! The frozen EPA takes complex centers. These minors retain those centers
through the truncated coefficient extraction and use auxiliary natural
numbers solely to supply the integer logarithmic weights. -/

noncomputable section

namespace LemniscateDyadic.Quadratic

open scoped BigOperators
open QuadraticPi OAI.PiExponent MvPowerSeries FormalLogTruncation JetGeometry
open LemniscateDataConstruction LemniscateExponentConditional
open LemniscateInterpolationMatrix LemniscateLogJetDeterminant LemniscateJetDeterminant
open SeparatedWeightPA

abbrev GridCenters (N m : ℕ) := Fin (N ^ 2) → Fin m → ℂ

def gridCenters {N m : ℕ} (a : Fin m → ℂ) : GridCenters N m :=
  fun j i => LemniscateDeterminant.gaussianCenter N j * a i

def jetMinor {ν cost : ℝ} (d : ScalarData ν cost) (q : Fin d.B.m → ℕ) (H : ℝ)
    (S : ℕ) (c : GridCenters d.N d.B.m) (sel : Row d q H → Column d q H) :
    Matrix (Row d q H) (Row d q H) ℂ :=
  fun r j => coeff (InterpolationMatrix.exponentVector r.2.val)
    (truncatedJet S (c r.1) (LemniscateDeterminant.localLogOrders q
      (1 / (d.B.theta : ℝ)) d.B.v0)
      (MvPolynomial.monomial (InterpolationMatrix.exponentVector (sel j).val.val) 1))

/-- The literal polynomial coefficient, with no restriction on the shifts. -/
def entry {m : ℕ} (S : ℕ) (T : Fin m → ℕ) (c : Fin m → ℂ)
    (s a b : ℕ) (β α : Fin m → ℕ) : ℂ :=
  (∏ i, ((α i).choose (β i) : ℂ)) *
    ((LemniscateArithmetic.baseTrunc S ^ a * Polynomial.X ^ b *
      ∏ i, (Polynomial.C (c i) + LemniscateArithmetic.logTrunc (T i)) ^
        (α i - β i)).coeff s)

theorem coeff_truncatedJet_eq_entry {m : ℕ} (S : ℕ) (T : Fin m → ℕ)
    (c : Fin m → ℂ) (b : Fin (m + 1) → ℕ) (e : Fin (m + 2) → ℕ) :
    coeff (InterpolationMatrix.exponentVector b)
        (truncatedJet S c T (MvPolynomial.monomial (InterpolationMatrix.exponentVector e) 1)) =
      entry S T c (b 0) (e 0) (e (0 : Fin (m + 1)).succ)
        (fun i => b i.succ) (fun i => e i.succ.succ) := by
  classical
  let A : LemniscateInterpolation.EllipticPolynomial m →ₐ[ℂ]
      MvPolynomial (Fin m) (Polynomial ℂ) :=
    MvPolynomial.aeval (Fin.cases (MvPolynomial.C (LemniscateArithmetic.baseTrunc S))
      (Fin.cases (MvPolynomial.C Polynomial.X) (fun i => MvPolynomial.X i +
        MvPolynomial.C (Polynomial.C (c i) + LemniscateArithmetic.logTrunc (T i)))))
  have hA : (FormalMatrixBridge.flatten m).comp A = truncatedJet S c T := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i using Fin.cases with
    | zero =>
      simp [A, truncatedJet, FormalMatrixBridge.flatten_C]
    | succ i =>
      cases i using Fin.cases with
      | zero =>
        simp only [AlgHom.comp_apply, A, truncatedJet, MvPolynomial.aeval_X,
          Fin.cases_succ, Fin.cases_zero, FormalMatrixBridge.flatten_C,
          Polynomial.coe_X, FormalLogJet.liftSeries_X]
      | succ i =>
        simp only [AlgHom.comp_apply, A, truncatedJet, MvPolynomial.aeval_X, Fin.cases_succ,
          map_add, FormalMatrixBridge.flatten_X, FormalMatrixBridge.flatten_C,
          Polynomial.coe_C, FormalLogJet.liftSeries_C]
        ring
  rw [← hA, AlgHom.comp_apply, FormalMatrixBridge.coeff_flatten,
    FormalMatrixBridge.exponentVector_tail]
  dsimp only [A]
  rw [MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [map_one, one_mul, InterpolationMatrix.exponentVector_apply, Fin.cases_zero,
    Fin.cases_succ, ← map_pow]
  have hshift := Denominators.Shift.coeff_shifted_product
    (fun i => Polynomial.C (c i) + LemniscateArithmetic.logTrunc (T i))
    (InterpolationMatrix.exponentVector (fun i => b i.succ))
    (InterpolationMatrix.exponentVector (fun i => e i.succ.succ))
  simp only [InterpolationMatrix.exponentVector_apply] at hshift
  rw [← mul_assoc, ← map_mul, MvPolynomial.coeff_C_mul, hshift]
  simp only [Finset.prod_mul_distrib]
  rw [show (∏ i : Fin m, ((e i.succ.succ).choose (b i.succ) : Polynomial ℂ)) =
      Polynomial.C (∏ i : Fin m, ((e i.succ.succ).choose (b i.succ) : ℂ)) by simp]
  rw [← mul_assoc, mul_comm _ (Polynomial.C _), mul_assoc, Polynomial.coeff_C_mul]
  rfl

theorem jetMinor_apply {ν cost : ℝ} (d : ScalarData ν cost) (q : Fin d.B.m → ℕ) (H : ℝ)
    (S : ℕ) (c : GridCenters d.N d.B.m) (sel : Row d q H → Column d q H)
    (r j : Row d q H) :
    jetMinor d q H S c sel r j = entry S (LemniscateDeterminant.localLogOrders
      q (1 / (d.B.theta : ℝ)) d.B.v0) (c r.1) (r.2.val 0)
      (LemniscateDeterminant.xDegree (sel j)) (LemniscateDeterminant.yDegree (sel j))
      (fun i => r.2.val i.succ) (LemniscateDeterminant.additiveDegree (sel j)) :=
  coeff_truncatedJet_eq_entry _ _ _ _ _

/-- Row transport at an integral cutoff keeps the indices definitionally. -/
def integralRowEquiv {ν cost : ℝ} (d : ScalarData ν cost) (q : Fin d.B.m → ℕ)
    (hq : ∀ i, 2 ≤ q i) (H : ℕ) :
    (Fin (d.N ^ 2) × JetIndex (LemniscateAnalyticRowData.rationalJetWeights d q) (H : ℚ))
      ≃ Row d q H :=
  (rowIndexEquiv d.N _ (LemniscateAnalyticRowData.rationalJetWeights_pos d q hq)
    (H : ℚ) _ _ _ (LemniscateAnalyticRowData.rationalJetWeights_cast d q)).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.subtypeEquivRight (fun _ => by
        rw [Rat.cast_natCast])))

end LemniscateDyadic.Quadratic

/-! Same-column analytic transport at arbitrary complex centers. The Galois
conjugate uses the chart at the unshifted base point. -/

noncomputable section

namespace LemniscateDyadic.Quadratic

open scoped BigOperators
open QuadraticPi OAI.PiExponent MvPowerSeries JetGeometry
open LemniscateDataConstruction LemniscateExponentConditional LemniscateSameMinorBound
open LemniscateAnalytic LemniscateAnalyticRowData LemniscateActualMinorTransport
open LemniscateLogJetDeterminant LemniscateJetDeterminant LemniscateJetParameter
open LemniscateJetMultiplier LemniscateLogParameterChart LemniscateAnalyticJetRealization
open LemniscateTranslatedDeterminant LemniscateClearedRowTaylor LemniscateInterpolationMatrix

/-- The analytic row tests are computed in a lattice-translated local chart
whose shift can be chosen independently of the actual interpolation centers. -/
def chartMinor {ν cost : ℝ} (d : ScalarData ν cost) (q : Fin d.B.m → ℕ) (H : ℝ)
    (c : GridCenters d.N d.B.m) (l : Fin (d.N ^ 2) → ℂ)
    (sel : Row d q H → Column d q H) : Matrix (Row d q H) (Row d q H) ℂ :=
  displacedMatrix basePoint (Nat.ceil (H / (d.B.w0 : ℝ)))
    (fun r => basePoint + l r.1) (rowOrder d q H) (rowBeta d q H)
    (fun r i => c r.1 i - l r.1)
    (fun j => LemniscateDeterminant.xDegree (sel j))
    (fun j => LemniscateDeterminant.yDegree (sel j))
    (fun j => LemniscateDeterminant.additiveDegree (sel j))

private theorem chartMultiplier_constant {m : ℕ} (l : ℂ) :
    MvPowerSeries.constantCoeff ((multiplierSeries l).toMvPowerSeries (0 : Fin (m + 1))) =
      omegaMultiplier (basePoint + l) := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← FormalLogTruncation.liftSeries_eq_toMvPowerSeries, FormalLogJet.coeff_liftSeries]
  rw [ite_eq_left (by ext i; rfl)]
  simp [multiplierSeries, basePoint, logParameter_zero]

set_option maxHeartbeats 800000 in
theorem norm_chartMinor_eq {ν cost : ℝ} (d : ScalarData ν cost) (q : Fin d.B.m → ℕ)
    (hq : ∀ i, 2 ≤ q i) (H S : ℕ) (hS : (H : ℝ) ≤ (S : ℝ) * (d.B.v0 : ℝ))
    (c : GridCenters d.N d.B.m) (l : Fin (d.N ^ 2) → ℂ)
    (hl : ∀ j, l j ∈ LemniscatePeriod.omegaPair.lattice)
    (sel : Row d q H → Column d q H) :
    ‖(chartMinor d q H c l sel).det‖ =
      (∏ j : Fin (d.N ^ 2), ‖omegaMultiplier (basePoint + l j)‖ ^
        (Nat.ceil ((H : ℝ) / (d.B.w0 : ℝ)) *
          Fintype.card ↥(strictWeightedSimplex (InterpolationMatrix.rowWeights
            (d.B.v0 : ℝ) (d.B.theta : ℝ) (MatrixArithmetic.logWeights q)) (H : ℝ)))) *
      ‖(jetMinor d q H S c sel).det‖ := by
  classical
  let v := rationalJetWeights d q
  let D := Nat.ceil ((H : ℝ) / (d.B.w0 : ℝ))
  let T := LemniscateDeterminant.localLogOrders q (1 / (d.B.theta : ℝ)) d.B.v0
  let hv := rationalJetWeights_pos d q hq
  let e := integralRowEquiv d q hq H
  let : Fintype (JetIndex v (H : ℚ)) :=
    Fintype.ofEquiv _ (FormalMatrixBridge.rationalJetIndexEquiv v hv _).symm
  let P : Column d q H → LemniscateInterpolation.EllipticPolynomial d.B.m :=
    fun j => MvPolynomial.monomial (InterpolationMatrix.exponentVector j.val.val) 1
  let f := fun a j => LemniscateInterpolation.formalJet (c j) (P a)
  let g := fun j => (multiplierSeries (l j)).toMvPowerSeries (0 : Fin (d.B.m + 1))
  have h := congrArg norm (det_selected_centerPacketMatrix_mul_pow v (fun i => (hv i).le)
    (H : ℚ) g D (fun a j => parameterMap ySeries ySeries_constant (f a j)) (fun r => sel (e r)))
  rw [norm_mul, norm_prod] at h
  simp only [norm_pow] at h
  rw [norm_det_selected_centerPacketMatrix_parameter v (fun i => (hv i).le) (H : ℚ)
    (fun _ => ySeries) (fun _ => ySeries_constant)
    (fun _ => by rw [ySeries_linear LemniscateOmegaNormalization.omegaPair_g₂_eq_four]; simp)
    f (fun r => sel (e r))] at h
  rw [det_selected_fullLog_eq_truncatedJet v (fun i => (hv i).le) (H : ℚ) S
    (rationalJetWeights_base_bound d q S H hS) T (rationalJetWeights_logOrder_le d q hq)
    c P (fun r => sel (e r))] at h
  have he₁ (r : Fin (d.N ^ 2) × JetIndex v (H : ℚ)) : (e r).1 = r.1 := rfl
  have he₂ (r : Fin (d.N ^ 2) × JetIndex v (H : ℚ)) :
      InterpolationMatrix.exponentVector (e r).2.val = r.2.val :=
    FormalMatrixBridge.exponentVector_coe _
  have hjet : (centerPacketMatrix v (H : ℚ)
      (fun a j => truncatedJet S (c j) T (P a))).submatrix id (fun r => sel (e r)) =
        (jetMinor d q H S c sel).submatrix e e := by
    ext r j
    simp only [Matrix.submatrix_apply, id_eq, centerPacketMatrix, jetMinor, he₁, he₂, P, T]
  have hchart : (centerPacketMatrix v (H : ℚ)
      (fun a j => g j ^ D * parameterMap ySeries ySeries_constant (f a j))).submatrix
        id (fun r => sel (e r)) = (chartMinor d q H c l sel).submatrix e e := by
    ext r j
    let r' := e r
    let a := sel (e j)
    have hexp : r.2.val = Finsupp.cons (rowOrder d q H r') (rowBeta d q H r') := by
      rw [← he₂ r]
      ext i
      cases i using Fin.cases <;>
        simp [r', rowOrder, rowBeta, InterpolationMatrix.exponentVector_apply]
    simp only [Matrix.submatrix_apply, centerPacketMatrix, id_eq, hexp, f, P, g]
    rw [← map_pow, coeff_lift_mul_parameter_formalJet
      LemniscateOmegaNormalization.omegaPair_g₂_eq_four]
    change _ = chartMinor d q H c l sel r' (e j)
    unfold chartMinor displacedMatrix
    have hh := displaced_rowTest_eq_coeff (l r.1) (hl r.1) D
      (LemniscateDeterminant.xDegree a) (LemniscateDeterminant.yDegree a)
      (rowOrder d q H r') (source_pole_le d q H hq a) (c r.1)
      (LemniscateDeterminant.additiveDegree a) (rowBeta d q H r')
    simpa only [r', a, he₁, D, LemniscateDeterminant.xDegree,
      LemniscateDeterminant.yDegree, LemniscateDeterminant.additiveDegree] using hh.symm
  rw [hjet, hchart, Matrix.det_submatrix_equiv_self, Matrix.det_submatrix_equiv_self] at h
  have hc : Fintype.card (JetIndex v (H : ℚ)) =
      Fintype.card ↥(strictWeightedSimplex (InterpolationMatrix.rowWeights
        (d.B.v0 : ℝ) (d.B.theta : ℝ) (MatrixArithmetic.logWeights q)) (H : ℝ)) := by
    simpa only [Rat.cast_natCast] using
      Fintype.card_congr (realJetIndexEquiv v hv (H : ℚ) _ (rationalJetWeights_cast d q))
  have hg (j) : constantCoeff (g j) = omegaMultiplier (basePoint + l j) :=
    chartMultiplier_constant (l j)
  rw [hc] at h
  simpa only [hg, D] using h

end LemniscateDyadic.Quadratic

/-! Integral row and column scaling for the selected minor. A supported
entry of bidegree (α, β) uses α − β powers of the quadratic denominator. -/

noncomputable section

namespace LemniscateDyadic.Quadratic

open scoped BigOperators
open QuadraticPi OAI.PiExponent
open LemniscateDataConstruction LemniscateExponentConditional LemniscateArithmetic

def gaussianScalar : GaussianInt →+* GaussianSqrtTwo := algebraMap _ _

@[simp] theorem complexEmbedding_gaussianScalar (z : GaussianInt) :
    complexEmbedding (gaussianScalar z) = (z : ℂ) := by simp [gaussianScalar]

@[simp] theorem complexConjugate_gaussianScalar (z : GaussianInt) :
    complexConjugate (gaussianScalar z) = (z : ℂ) := by simp [gaussianScalar]

def gridInteger {N : ℕ} (j : Fin (N ^ 2)) : GaussianSqrtTwo :=
  let v := LemniscateDeterminant.gridEquiv N j
  gaussianScalar ⟨v.1.val, v.2.val⟩

@[simp] theorem complexEmbedding_gridInteger {N : ℕ} (j : Fin (N ^ 2)) :
    complexEmbedding (gridInteger j) = LemniscateDeterminant.gaussianCenter N j := by
  rw [gridInteger, complexEmbedding_gaussianScalar, GaussianInt.toComplex_def₂]
  rfl

@[simp] theorem complexConjugate_gridInteger {N : ℕ} (j : Fin (N ^ 2)) :
    complexConjugate (gridInteger j) = LemniscateDeterminant.gaussianCenter N j := by
  rw [gridInteger, complexConjugate_gaussianScalar, GaussianInt.toComplex_def₂]
  rfl

private def integralLog (T : ℕ) : Polynomial ℤ :=
  (LemniscateLocal.ellipticLog_trunc_lcm_cleared T).choose

private theorem map_integralLog (T : ℕ) :
    (integralLog T).map (Int.castRingHom ℂ) = Polynomial.C (Nat.lcmUpto (T - 1) : ℂ) * logTrunc T := by
  have h := congrArg (Polynomial.map (algebraMap ℚ ℂ))
    (LemniscateLocal.ellipticLog_trunc_lcm_cleared T).choose_spec
  simpa [integralLog, logTrunc, Polynomial.map_map,
    RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)] using h

/-- Separate row and column scaling, expressed with full denominator powers
so that the same determinant factor works for all permutations. -/
def scale {I : Type*} {m : ℕ} (β α : I → Fin m → ℕ)
    (z : Fin m → ℂ) (A : Matrix I I ℂ) : Matrix I I ℂ :=
  fun r j => (∏ i, z i ^ α j i) / (∏ i, z i ^ β r i) * A r j

theorem det_scale {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (β α : I → Fin m → ℕ) (z : Fin m → ℂ) (A : Matrix I I ℂ) :
    (scale β α z A).det = ((∏ j, ∏ i, z i ^ α j i) /
      (∏ r, ∏ i, z i ^ β r i)) * A.det := by
  let C : Matrix I I ℂ := Matrix.of fun r j => (∏ i, z i ^ α j i) * A r j
  have h : scale β α z A = Matrix.of fun r j => (∏ i, z i ^ β r i)⁻¹ * C r j := by
    ext r j
    simp only [scale, C, Matrix.of_apply, div_eq_mul_inv]
    ring
  rw [h, Matrix.det_mul_column]
  dsimp only [C]
  rw [Matrix.det_mul_row, Finset.prod_inv_distrib, div_eq_mul_inv]
  ring

theorem log_norm_det_scale {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (β α : I → Fin m → ℕ) (z : Fin m → ℂ) (A : Matrix I I ℂ)
    (hz : ∀ i, z i ≠ 0) (hA : A.det ≠ 0) :
    Real.log ‖(scale β α z A).det‖ = Real.log ‖A.det‖ +
      ∑ i, ((∑ j, (α j i : ℝ)) - ∑ r, (β r i : ℝ)) * Real.log ‖z i‖ := by
  have hp (η : I → Fin m → ℕ) : (∏ j, ∏ i, z i ^ η j i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ =>
      Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hz i)))
  rw [det_scale, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (div_ne_zero (hp α) (hp β)))
    (norm_ne_zero_iff.mpr hA), norm_div, Real.log_div (norm_ne_zero_iff.mpr (hp α))
      (norm_ne_zero_iff.mpr (hp β))]
  have h (η : I → Fin m → ℕ) : Real.log ‖∏ j, ∏ i, z i ^ η j i‖ =
      ∑ i, (∑ j, (η j i : ℝ)) * Real.log ‖z i‖ := by
    simp only [norm_prod, norm_pow]
    rw [Real.log_prod (fun j _ => Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ (norm_ne_zero_iff.mpr (hz i)))]
    simp_rw [Real.log_prod (fun i _ => pow_ne_zero _ (norm_ne_zero_iff.mpr (hz i))),
      Real.log_pow, Finset.sum_mul]
    exact Finset.sum_comm
  rw [h, h, ← Finset.sum_sub_distrib, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private def clearedEntry {m : ℕ} (S : ℕ) (T e : Fin m → ℕ)
    (x y : Fin m → GaussianSqrtTwo) (s a b : ℕ) (β α : Fin m → ℕ) : GaussianSqrtTwo :=
  (∏ i, ((α i).choose (β i) : GaussianSqrtTwo)) *
    (( (PowerSeries.trunc S LemniscateLocal.localX).map (Int.castRingHom GaussianSqrtTwo) ^ a *
      Polynomial.X ^ b * ∏ i,
        Polynomial.C ((Nat.lcmUpto (T i - 1) : GaussianSqrtTwo) ^
          (e i - (α i - β i))) *
        (Polynomial.C ((Nat.lcmUpto (T i - 1) : GaussianSqrtTwo) * x i) +
          Polynomial.C (y i) * (integralLog (T i)).map (Int.castRingHom GaussianSqrtTwo)) ^
            (α i - β i)).coeff s)

private theorem map_clearedEntry {m : ℕ} (f : GaussianSqrtTwo →+* ℂ)
    (S : ℕ) (T e : Fin m → ℕ) (x y : Fin m → GaussianSqrtTwo)
    (s a b : ℕ) (β α : Fin m → ℕ) (hy : ∀ i, f (y i) ≠ 0) (he : ∀ i, α i ≤ e i) :
    f (clearedEntry S T e x y s a b β α) =
      (∏ i, (Nat.lcmUpto (T i - 1) : ℂ) ^ e i) *
      ((∏ i, f (y i) ^ α i) / (∏ i, f (y i) ^ β i) *
        entry S T (fun i => f (x i) / f (y i)) s a b β α) := by
  classical
  by_cases hb : ∀ i, β i ≤ α i
  · have hq (i : Fin m) : f (y i) ^ α i / f (y i) ^ β i = f (y i) ^ (α i - β i) :=
      (pow_sub₀ (f (y i)) (hy i) (hb i)).symm
    have hg (i : Fin m) :
        Polynomial.C ((Nat.lcmUpto (T i - 1) : ℂ) ^ (e i - (α i - β i))) *
          (Polynomial.C ((Nat.lcmUpto (T i - 1) : ℂ) * f (x i)) +
            Polynomial.C (f (y i)) *
              (Polynomial.C (Nat.lcmUpto (T i - 1) : ℂ) * logTrunc (T i))) ^
            (α i - β i) =
          Polynomial.C ((Nat.lcmUpto (T i - 1) : ℂ) ^ e i * f (y i) ^ (α i - β i)) *
            (Polynomial.C (f (x i) / f (y i)) + logTrunc (T i)) ^ (α i - β i) := by
      have hh :
          Polynomial.C ((Nat.lcmUpto (T i - 1) : ℂ) * f (x i)) +
            Polynomial.C (f (y i)) *
              (Polynomial.C (Nat.lcmUpto (T i - 1) : ℂ) * logTrunc (T i)) =
          Polynomial.C (Nat.lcmUpto (T i - 1) : ℂ) * Polynomial.C (f (y i)) *
            (Polynomial.C (f (x i) / f (y i)) + logTrunc (T i)) := by
        rw [mul_add, ← map_mul, ← map_mul, mul_assoc, mul_div_cancel₀ _ (hy i)]
        simp only [map_mul]
        ring
      rw [hh, mul_pow, mul_pow, ← map_pow, ← map_pow, ← mul_assoc, ← mul_assoc,
        ← map_mul, ← pow_add, Nat.sub_add_cancel ((Nat.sub_le _ _).trans (he i)), map_mul]
    let L := fun i => Nat.lcmUpto (T i - 1)
    let G : Fin m → Polynomial GaussianSqrtTwo := fun i =>
      Polynomial.C ((L i : GaussianSqrtTwo) ^ (e i - (α i - β i))) *
        (Polynomial.C ((L i : GaussianSqrtTwo) * x i) +
          Polynomial.C (y i) * (integralLog (T i)).map (Int.castRingHom GaussianSqrtTwo)) ^
            (α i - β i)
    let P : Polynomial GaussianSqrtTwo :=
      (PowerSeries.trunc S LemniscateLocal.localX).map (Int.castRingHom GaussianSqrtTwo) ^ a *
        Polynomial.X ^ b
    let V : Fin m → Polynomial ℂ := fun i =>
      (Polynomial.C (f (x i) / f (y i)) + logTrunc (T i)) ^ (α i - β i)
    have hG (i : Fin m) : (G i).map f =
        Polynomial.C ((L i : ℂ) ^ e i * f (y i) ^ (α i - β i)) * V i := by
      simp only [G, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_add,
        map_pow, map_mul, map_natCast, Polynomial.map_natCast, Polynomial.map_map,
        RingHom.ext_int (f.comp (Int.castRingHom GaussianSqrtTwo)) (Int.castRingHom ℂ), map_integralLog]
      simpa only [L, V, Polynomial.C_pow, Polynomial.C_mul, Polynomial.C_eq_natCast] using hg i
    have hP : P.map f = baseTrunc S ^ a * Polynomial.X ^ b := by
      simp only [P, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_map, Polynomial.map_X,
        RingHom.ext_int (f.comp (Int.castRingHom GaussianSqrtTwo)) (Int.castRingHom ℂ), baseTrunc]
    have hprod : (∏ i, G i).map f =
        Polynomial.C ((∏ i, (L i : ℂ) ^ e i) * (∏ i, f (y i) ^ (α i - β i))) *
          (∏ i, V i) := by
      change (Polynomial.mapRingHom f) (∏ i, G i) = _
      rw [map_prod]
      simp_rw [Polynomial.coe_mapRingHom, hG]
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_mul_distrib]
    change f ((∏ i, ((α i).choose (β i) : GaussianSqrtTwo)) * (P * ∏ i, G i).coeff s) = _
    rw [map_mul, map_prod, ← Polynomial.coeff_map, Polynomial.map_mul, hP, hprod,
      ← Finset.prod_div_distrib]
    simp only [map_natCast, hq, entry, L]
    rw [← mul_assoc, mul_comm (baseTrunc S ^ a * Polynomial.X ^ b) _, mul_assoc,
      Polynomial.coeff_C_mul]
    ring
  · push Not at hb
    obtain ⟨i, hi⟩ := hb
    have hz : ∀ (R : Type) [CommRing R], (∏ j, ((α j).choose (β j) : R)) = 0 :=
      fun R _ => Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.choose_eq_zero_of_lt hi])
    simp [clearedEntry, entry, hz]

abbrev beta {ν cost : ℝ} {d : ScalarData ν cost} {q : Fin d.B.m → ℕ} {H : ℝ}
    (r : Row d q H) (i : Fin d.B.m) : ℕ := r.2.val i.succ

abbrev alpha {ν cost : ℝ} {d : ScalarData ν cost} {q : Fin d.B.m → ℕ} {H : ℝ}
    (sel : Row d q H → Column d q H) (j : Row d q H) :=
  LemniscateDeterminant.additiveDegree (sel j)

/-- Both embeddings of the same integral determinant, with the precise
denominator cost separated from the conjugate analytic estimate. -/
theorem integral_minor {ν cost : ℝ} (d : ScalarData ν cost) (q : Fin d.B.m → ℕ)
    (hq : ∀ i, 2 ≤ q i) (H : ℝ) (S : ℕ) (x y : Fin d.B.m → IntSqrtTwo)
    (sel : Row d q H → Column d q H) :
    ∃ z : GaussianSqrtTwo,
      (∀ (f : GaussianSqrtTwo →+* ℂ),
        (∀ j, f (gridInteger j) = LemniscateDeterminant.gaussianCenter d.N j) →
        (∀ i, f (includeReal (y i)) ≠ 0) →
        f z = ((MatrixArithmetic.denominator q
          (MatrixArithmetic.truncationOrders q (1 / (d.B.theta : ℝ)) d.B.v0) H : ℝ) : ℂ) ^
          Fintype.card (Row d q H) *
          (scale beta (alpha sel) (fun i => f (includeReal (y i)))
            (jetMinor d q H S (gridCenters
              (fun i => f (includeReal (x i)) / f (includeReal (y i)))) sel)).det) := by
  classical
  let T := LemniscateDeterminant.localLogOrders q (1 / (d.B.theta : ℝ)) d.B.v0
  let e := fun i => ⌊H / MatrixArithmetic.logWeights q i⌋₊
  let A : Matrix (Row d q H) (Row d q H) GaussianSqrtTwo := fun r j =>
    clearedEntry S T e (fun i => gridInteger r.1 * includeReal (x i))
      (fun i => includeReal (y i)) (r.2.val 0)
      (LemniscateDeterminant.xDegree (sel j)) (LemniscateDeterminant.yDegree (sel j))
      (beta r) (alpha sel j)
  refine ⟨A.det, fun f hf hy' => ?_⟩
  have hA : A.map f = ((MatrixArithmetic.denominator q
      (MatrixArithmetic.truncationOrders q (1 / (d.B.theta : ℝ)) d.B.v0) H : ℝ) : ℂ) •
      scale beta (alpha sel) (fun i => f (includeReal (y i)))
        (jetMinor d q H S (gridCenters
          (fun i => f (includeReal (x i)) / f (includeReal (y i)))) sel) := by
    ext r j
    change f (A r j) = _
    dsimp only [A]
    simp only [Matrix.smul_apply, smul_eq_mul]
    have hdeg : ∀ i, alpha sel j i ≤ e i :=
      LemniscateDeterminant.column_coordinate_le_floor
        (by exact_mod_cast d.B.w0_pos) (fun i => MatrixArithmetic.ceil_log_weight_pos (hq i)) (sel j)
    rw [map_clearedEntry f S T e _ _ _ _ _ _ _ hy' hdeg]
    simp only [jetMinor_apply, scale, map_mul,
      hf, mul_div_assoc, MatrixArithmetic.denominator, T, LemniscateDeterminant.localLogOrders,
      Nat.add_sub_cancel, Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_natCast, e,
      alpha, beta]
    rfl
  rw [RingHom.map_det]
  change (A.map f).det = _
  rw [hA, Matrix.det_smul]

end LemniscateDyadic.Quadratic

/-! A single-place estimate at the conjugate centers. Its dependence on
each conjugate coordinate is precisely the remaining additive degree. -/

noncomputable section

namespace LemniscateDyadic.Quadratic

open scoped BigOperators
open QuadraticPi OAI.PiExponent
open LemniscateDataConstruction LemniscateExponentConditional LemniscateSameMinorBound
open LemniscateAnalytic LemniscateAnalyticRowData LemniscateActualMinorTransport
open LemniscateTranslatedDeterminant LemniscateDisplacementExpansion

theorem norm_jetMinor_le_chartMinor {ν cost : ℝ} (d : ScalarData ν cost)
    (q : Fin d.B.m → ℕ) (hq : ∀ i, 2 ≤ q i) (H S : ℕ)
    (hS : (H : ℝ) ≤ (S : ℝ) * (d.B.v0 : ℝ))
    (c : GridCenters d.N d.B.m) (l : Fin (d.N ^ 2) → ℂ)
    (hl : ∀ j, l j ∈ LemniscatePeriod.omegaPair.lattice)
    (hinv : ∀ j, let s := omegaMultiplier (basePoint + l j)
      s ≠ 0 ∧ ∀ D : ℕ, ‖s⁻¹ ^ D‖ ≤ omegaInverseConstant ^ D)
    (sel : Row d q H → Column d q H) :
    ‖(jetMinor d q H S c sel).det‖ ≤
      omegaInverseConstant ^ (Nat.ceil ((H : ℝ) / (d.B.w0 : ℝ)) * Fintype.card (Row d q H)) *
        ‖(chartMinor d q H c l sel).det‖ := by
  exact norm_le_of_packet_multiplier_identity
    (κ := ↥(strictWeightedSimplex (InterpolationMatrix.rowWeights
      (d.B.v0 : ℝ) (d.B.theta : ℝ) (MatrixArithmetic.logWeights q)) (H : ℝ)))
    (fun j => omegaMultiplier (basePoint + l j))
    (Nat.ceil ((H : ℝ) / (d.B.w0 : ℝ))) omegaInverseConstant
    (jetMinor d q H S c sel).det (chartMinor d q H c l sel).det
    (fun j => (hinv j).1) (zero_le_one.trans omegaInverseConstant_one_le)
    (fun j => (hinv j).2 _) (norm_chartMinor_eq d q hq H S hS c l hl sel)

private theorem fixed_chart_growth :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D a b : ℕ, 2 * a + 3 * b ≤ D →
      ∀ u : ℂ, ‖u‖ ≤ 1 / 2 →
        ‖omegaMonomialColumn D a b (basePoint + Complex.log (1 + u))‖ ≤
          Real.exp ((D : ℝ) * C) := by
  obtain ⟨A, hA, hg⟩ := omegaMonomialColumn_uniform_growth
  let R := ‖basePoint‖ + 1
  refine ⟨Real.log A + Real.pi * (R / Lemniscate.Omega + 1) ^ 2,
    add_nonneg (Real.log_nonneg hA) (by positivity), ?_⟩
  intro D a b hd u hu
  have hR : ‖basePoint + Complex.log (1 + u)‖ ≤ R := by
    have h := Complex.norm_log_one_add_half_le_self hu
    unfold R
    linarith [norm_add_le basePoint (Complex.log (1 + u))]
  have hΘ := omegaThetaArgument_im_sq_le (by dsimp [R]; positivity) hR
  apply (hg D a b hd _).trans
  rw [← Real.exp_log (zero_lt_one.trans_le hA), ← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_monotone
  rw [Real.log_exp]
  linarith [mul_le_mul_of_nonneg_left hΘ (show 0 ≤ (D : ℝ) * Real.pi by positivity)]

def chartCost : ℝ := fixed_chart_growth.choose

theorem chartCost_nonneg : 0 ≤ chartCost := fixed_chart_growth.choose_spec.1

def gridCost (N : ℕ) : ℝ := 2 * (Real.sqrt 2 * (N : ℝ) + 1)

theorem gridCost_one_le (N : ℕ) : 1 ≤ gridCost N := by
  unfold gridCost
  nlinarith [show 0 ≤ Real.sqrt 2 * (N : ℝ) by positivity]

private theorem scaled_chart_entry_le {ν cost : ℝ} (d : ScalarData ν cost)
    (q : Fin d.B.m → ℕ) (hq : ∀ i, 2 ≤ q i) (H wmin : ℝ)
    (hwmin : 0 < wmin) (hw : ∀ i, wmin ≤ MatrixArithmetic.logWeights q i)
    (z : Fin d.B.m → ℂ) (sel : Row d q H → Column d q H) (r j : Row d q H) :
    ‖scale beta (alpha sel) (fun i => ((max 1 ‖z i‖ : ℝ) : ℂ)⁻¹)
      (chartMinor d q H (gridCenters z) (fun _ => 0) sel) r j‖ ≤
      (2 : ℝ) ^ rowOrder d q H r *
        Real.exp ((Nat.ceil (H / (d.B.w0 : ℝ)) : ℝ) * chartCost +
          (H / wmin) * Real.log (gridCost d.N)) := by
  classical
  let A := alpha sel j
  let B := beta r
  let D := Nat.ceil (H / (d.B.w0 : ℝ))
  let M := fun i => max 1 ‖z i‖
  let W := Real.sqrt 2 * (d.N : ℝ) + 1
  have hm (i) : 0 < M i := zero_lt_one.trans_le (le_max_left _ _)
  have hmC (i) : ((M i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hm i).ne'
  have hW : 1 ≤ W := le_add_of_nonneg_left (by positivity)
  have hp := source_pole_le d q H hq (sel j)
  have hsum := MatrixTranslationBounds.sum_exponents_le (MatrixArithmetic.logWeights q)
    A H wmin hwmin hw (source_additive_weight_le d q H hq (sel j))
  by_cases hs : ∀ i, B i ≤ A i
  · have hratio : (∏ i, ((M i : ℝ) : ℂ)⁻¹ ^ A i) /
          (∏ i, ((M i : ℝ) : ℂ)⁻¹ ^ B i) =
        ∏ i, (((M i : ℝ) : ℂ)⁻¹) ^ (A i - B i) := by
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl (fun i _ => (pow_sub₀ _ (inv_ne_zero (hmC i)) (hs i)).symm)
    have htest : ‖chartMinor d q H (gridCenters z) (fun _ => 0) sel r j‖ ≤
        (2 : ℝ) ^ rowOrder d q H r *
          (Real.exp ((D : ℝ) * chartCost) *
            ∏ i, ((2 : ℝ) ^ A i) * (W * M i) ^ (A i - B i)) := by
      unfold chartMinor displacedMatrix
      apply AnalyticCollision.norm_rowTest_le
      intro u hu
      have hu' : ‖u‖ ≤ (1 : ℝ) / 2 := by
        exact le_of_eq (by simpa only [Metric.mem_sphere, dist_zero_right] using hu)
      have hlog : ‖Complex.log (1 + u)‖ ≤ 1 := by
        linarith [Complex.norm_log_one_add_half_le_self hu']
      have hshift (i) : ‖basePoint + Complex.log (1 + u) - basePoint +
          gridCenters z r.1 i‖ ≤ W * M i := by
        rw [show basePoint + Complex.log (1 + u) - basePoint = Complex.log (1 + u) by ring]
        apply (norm_add_le _ _).trans
        rw [gridCenters, norm_mul]
        have hg := LemniscateGrid.norm_point_le_sqrt_two_mul
          (LemniscateDeterminant.gridEquiv d.N r.1)
        have hz : ‖z i‖ ≤ M i := le_max_right _ _
        calc
          _ ≤ 1 + (Real.sqrt 2 * (d.N : ℝ)) * M i :=
            add_le_add hlog (mul_le_mul hg hz (norm_nonneg _) (by positivity))
          _ ≤ _ := by dsimp [W]; nlinarith [le_max_left 1 ‖z i‖]
      simp only [add_zero, sub_zero, displacedColumn, norm_mul, norm_prod, norm_pow,
        Complex.norm_natCast]
      apply mul_le_mul (fixed_chart_growth.choose_spec.2 _ _ _ hp u hu') _
        (by positivity) (Real.exp_pos _).le
      apply Finset.prod_le_prod₀ (fun i _ => by positivity)
      intro i _
      exact mul_le_mul (by exact_mod_cast Nat.choose_le_two_pow (A i) (B i))
        (pow_le_pow_left₀ (norm_nonneg _) (hshift i) _) (by positivity) (by positivity)
    change ‖((∏ i, ((M i : ℝ) : ℂ)⁻¹ ^ A i) /
      (∏ i, ((M i : ℝ) : ℂ)⁻¹ ^ B i)) * _‖ ≤ _
    rw [hratio, norm_mul, norm_prod]
    simp only [norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hm _)]
    apply (mul_le_mul_of_nonneg_left htest (by positivity)).trans
    have hcancel (i) : (M i)⁻¹ ^ (A i - B i) *
        ((2 : ℝ) ^ A i * (W * M i) ^ (A i - B i)) =
        (2 : ℝ) ^ A i * W ^ (A i - B i) := by
      rw [mul_pow, inv_pow]
      field_simp [pow_ne_zero _ (hm i).ne']
    rw [show (∏ i, (M i)⁻¹ ^ (A i - B i)) *
        ((2 : ℝ) ^ rowOrder d q H r * (Real.exp ((D : ℝ) * chartCost) *
          ∏ i, (2 : ℝ) ^ A i * (W * M i) ^ (A i - B i))) =
        (2 : ℝ) ^ rowOrder d q H r * (Real.exp ((D : ℝ) * chartCost) *
          ∏ i, (2 : ℝ) ^ A i * W ^ (A i - B i)) by
            calc
              _ = (2 : ℝ) ^ rowOrder d q H r * (Real.exp ((D : ℝ) * chartCost) *
                    ∏ i, (M i)⁻¹ ^ (A i - B i) *
                      ((2 : ℝ) ^ A i * (W * M i) ^ (A i - B i))) := by
                  simp only [Finset.prod_mul_distrib]
                  ring
              _ = _ := by simp_rw [hcancel]]
    rw [Real.exp_add]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    calc
      _ ≤ ∏ i, (2 * W) ^ A i := by
        apply Finset.prod_le_prod₀ (fun i _ => by positivity)
        intro i _
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hW (Nat.sub_le _ _)) (by positivity)
      _ ≤ _ := by
        rw [Finset.prod_pow_eq_pow_sum]
        change gridCost d.N ^ (∑ i, A i) ≤ _
        rw [show gridCost d.N ^ (∑ i, A i) =
            Real.exp ((∑ i, A i : ℕ) * Real.log (gridCost d.N)) by
          rw [Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans_le (gridCost_one_le _))]]
        exact Real.exp_monotone (mul_le_mul_of_nonneg_right hsum
          (Real.log_nonneg (gridCost_one_le _)))
  · push Not at hs
    obtain ⟨i, hi⟩ := hs
    have hz : chartMinor d q H (gridCenters z) (fun _ => 0) sel r j = 0 := by
      unfold chartMinor displacedMatrix
      have he : (fun u => displacedColumn basePoint D (LemniscateDeterminant.xDegree (sel j))
          (LemniscateDeterminant.yDegree (sel j)) A (rowBeta d q H r)
          (gridCenters z r.1) (basePoint + Complex.log (1 + u))) = fun _ => 0 := by
        funext u
        unfold displacedColumn
        rw [Finset.prod_eq_zero (Finset.mem_univ i)]
        · simp
        · simp [rowBeta, A, B, Nat.choose_eq_zero_of_lt hi]
      change AnalyticCollision.rowTest (rowOrder d q H r) _ = _
      simp only [add_zero, sub_zero]
      change AnalyticCollision.rowTest (rowOrder d q H r)
        (fun u => displacedColumn basePoint D (LemniscateDeterminant.xDegree (sel j))
          (LemniscateDeterminant.yDegree (sel j)) A (rowBeta d q H r)
          (gridCenters z r.1) (basePoint + Complex.log (1 + u))) = 0
      rw [he]
      have hz := AnalyticCollision.norm_rowTest_le (D := 0) (f := fun _ => (0 : ℂ))
        (fun _ _ => by simp) (rowOrder d q H r)
      exact norm_eq_zero.mp (le_antisymm (by simpa only [mul_zero] using hz) (norm_nonneg _))
    simp only [scale, hz, mul_zero, norm_zero]
    positivity


/-- The weighted cost outside the conjugate chart, grouped by coordinate. -/
def totalDegree {I : Type*} [Fintype I] {m : ℕ}
    (β α : I → Fin m → ℕ) (i : Fin m) : ℝ :=
  (∑ j, (α j i : ℝ)) - ∑ r, (β r i : ℝ)

def conjugatePoleCost : ℝ := chartCost + Real.log omegaInverseConstant

theorem conjugatePoleCost_nonneg : 0 ≤ conjugatePoleCost :=
  add_nonneg chartCost_nonneg (Real.log_nonneg omegaInverseConstant_one_le)

/-- The unshifted Galois conjugate has a height cost only in the supported
additive degrees. The remaining costs come from the local elliptic chart,
the Cauchy row order, and the number of Leibniz terms. -/
theorem unshifted_log_det_le {ν cost : ℝ} (d : ScalarData ν cost)
    (q : Fin d.B.m → ℕ) (hq : ∀ i, 2 ≤ q i) (wmin : ℝ)
    (hmin : 0 < wmin) (hw : ∀ i, wmin ≤ MatrixArithmetic.logWeights q i)
    (H S : ℕ) (hH : 0 < H) (hS : (H : ℝ) ≤ (S : ℝ) * (d.B.v0 : ℝ))
    (z : Fin d.B.m → ℂ) (sel : Row d q H → Column d q H)
    (hne : (jetMinor d q H S (gridCenters z) sel).det ≠ 0) :
    Real.log ‖(jetMinor d q H S (gridCenters z) sel).det‖ ≤
      (∑ i, totalDegree beta (alpha sel) i * Real.log (max 1 ‖z i‖)) +
      rowCount d q H * (H : ℝ) *
        (conjugatePoleCost / (d.B.w0 : ℝ) + Real.log 2 / (d.B.v0 : ℝ) +
          Real.log (gridCost d.N) / wmin +
          conjugatePoleCost / H + Real.log (rowCount d q H) / H) := by
  classical
  let I := Row d q H
  let M : ℝ := Fintype.card I
  let D := Nat.ceil ((H : ℝ) / (d.B.w0 : ℝ))
  let E := Real.exp ((D : ℝ) * chartCost + ((H : ℝ) / wmin) * Real.log (gridCost d.N))
  let A := chartMinor d q H (gridCenters z) (fun _ => 0) sel
  let B := scale beta (alpha sel) (fun i => ((max 1 ‖z i‖ : ℝ) : ℂ)⁻¹) A
  have hM : 0 < M := by
    change (0 : ℝ) < (Fintype.card I : ℝ)
    exact_mod_cast row_card_pos d q H hq (by exact_mod_cast hH)
  have hv0 : 0 < (d.B.v0 : ℝ) := by exact_mod_cast d.B.v0_pos
  have hw0 : 0 < (d.B.w0 : ℝ) := by exact_mod_cast d.B.w0_pos
  have hHR : 0 < (H : ℝ) := by exact_mod_cast hH
  have hinv : ∀ j : Fin (d.N ^ 2), let u := omegaMultiplier (basePoint + 0)
      u ≠ 0 ∧ ∀ n : ℕ, ‖u⁻¹ ^ n‖ ≤ omegaInverseConstant ^ n := by
    intro _
    let w : LemniscateGrid.Index 1 := (⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩)
    have hw₀ : LemniscateGrid.point w = 0 := by
      apply Complex.ext <;> simp [w, LemniscateGrid.point]
    simpa only [hw₀, mul_zero] using omegaInverseConstant_bound 1 w
  have ht := norm_jetMinor_le_chartMinor d q hq H S hS (gridCenters z) (fun _ => 0)
    (fun _ => zero_mem _) hinv sel
  have hA : A.det ≠ 0 := by
    intro h
    rw [h, norm_zero, mul_zero] at ht
    exact (not_le_of_gt (norm_pos_iff.mpr hne)) ht
  have hB : B.det ≠ 0 := by
    dsimp only [B]
    rw [det_scale]
    exact mul_ne_zero (div_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun _ _ => Finset.prod_ne_zero_iff.mpr fun i _ =>
        pow_ne_zero _ (inv_ne_zero (by exact_mod_cast (ne_of_gt
          (zero_lt_one.trans_le (le_max_left 1 ‖z i‖))))))
      (Finset.prod_ne_zero_iff.mpr fun _ _ => Finset.prod_ne_zero_iff.mpr fun i _ =>
        pow_ne_zero _ (inv_ne_zero (by exact_mod_cast (ne_of_gt
          (zero_lt_one.trans_le (le_max_left 1 ‖z i‖))))))) hA
  let C : Matrix I I ℂ := fun r j => (2 : ℂ)⁻¹ ^ rowOrder d q H r * B r j
  have hC (r j : I) : ‖C r j‖ ≤ E := by
    have hh := scaled_chart_entry_le d q hq H wmin hmin hw z sel r j
    change ‖B r j‖ ≤ (2 : ℝ) ^ rowOrder d q H r * E at hh
    simp only [C, norm_mul, norm_pow, norm_inv, Complex.norm_ofNat, inv_pow]
    exact (inv_mul_le_iff₀ (by positivity)).2 hh
  have hd := AnalyticCollision.norm_det_le_factorial_mul_pow C (Real.exp_pos _).le hC
  have heq : ‖C.det‖ = (2 : ℝ)⁻¹ ^ (∑ r : I, rowOrder d q H r) * ‖B.det‖ := by
    rw [show C = Matrix.of (fun r j => (2 : ℂ)⁻¹ ^ rowOrder d q H r * B r j) from rfl,
      Matrix.det_mul_column]
    simp only [norm_mul, norm_pow, norm_inv, Complex.norm_two, Finset.prod_pow_eq_pow_sum]
  rw [heq, inv_pow, inv_mul_le_iff₀ (by positivity)] at hd
  have hfact : ((Fintype.card I).factorial : ℝ) ≤ M ^ Fintype.card I := by
    change ((Fintype.card I).factorial : ℝ) ≤ (Fintype.card I : ℝ) ^ Fintype.card I
    exact_mod_cast Nat.factorial_le_pow (Fintype.card I)
  have hlog := Real.log_le_log (norm_pos_iff.mpr hB)
    (hd.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hfact (by positivity)) (by positivity)))
  rw [Real.log_mul (pow_ne_zero _ (by norm_num)) (mul_ne_zero
    (pow_ne_zero _ hM.ne') (pow_ne_zero _ (Real.exp_pos _).ne')),
    Real.log_mul (pow_ne_zero _ hM.ne') (pow_ne_zero _ (Real.exp_pos _).ne'),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  change _ ≤ _ + (_ * Real.log M + _ * Real.log E) at hlog
  have hE : Real.log E = (D : ℝ) * chartCost + (H : ℝ) / wmin * Real.log (gridCost d.N) :=
    Real.log_exp _
  rw [hE] at hlog
  have hbLog := log_norm_det_scale beta (alpha sel) (fun i =>
    ((max 1 ‖z i‖ : ℝ) : ℂ)⁻¹) A (fun i => inv_ne_zero (by
      exact_mod_cast (ne_of_gt (zero_lt_one.trans_le (le_max_left 1 ‖z i‖))))) hA
  change Real.log ‖B.det‖ = _ at hbLog
  rw [hbLog] at hlog
  have hmax (i : Fin d.B.m) : |max 1 ‖z i‖| = max 1 ‖z i‖ :=
    abs_of_pos (zero_lt_one.trans_le (le_max_left _ _))
  simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, hmax, Real.log_inv, mul_neg,
    Finset.sum_neg_distrib] at hlog
  have htLog := Real.log_le_log (norm_pos_iff.mpr hne) ht
  rw [Real.log_mul (pow_ne_zero _ (zero_lt_one.trans_le omegaInverseConstant_one_le).ne')
    (norm_ne_zero_iff.mpr hA), Real.log_pow, Nat.cast_mul] at htLog
  have hrow := mul_le_mul_of_nonneg_right (row_order_sum_le d q H hq) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  have hD : (D : ℝ) ≤ (H : ℝ) / (d.B.w0 : ℝ) + 1 := (Nat.ceil_lt_add_one (div_nonneg hHR.le hw0.le)).le
  have hcost := mul_le_mul_of_nonneg_right hD (mul_nonneg hM.le conjugatePoleCost_nonneg)
  have he : M * (H : ℝ) *
      (conjugatePoleCost / (d.B.w0 : ℝ) + Real.log 2 / (d.B.v0 : ℝ) +
        Real.log (gridCost d.N) / wmin + conjugatePoleCost / H + Real.log M / H) =
      ((H : ℝ) / (d.B.w0 : ℝ) + 1) * (M * conjugatePoleCost) +
        (M * H / (d.B.v0 : ℝ)) * Real.log 2 +
          M * (H / wmin * Real.log (gridCost d.N) + Real.log M) := by
    field_simp
    ring
  change _ ≤ _ + M * (H : ℝ) *
    (conjugatePoleCost / (d.B.w0 : ℝ) + Real.log 2 / (d.B.v0 : ℝ) +
      Real.log (gridCost d.N) / wmin + conjugatePoleCost / H + Real.log M / H)
  rw [he]
  unfold totalDegree conjugatePoleCost at *
  dsimp only [M, I, D] at *
  nlinarith only [htLog, hlog, hrow, hcost]

end LemniscateDyadic.Quadratic

noncomputable section

namespace LemniscateDyadic.Quadratic

open scoped BigOperators Topology
open Filter QuadraticPi OAI.PiExponent
open LemniscateDataConstruction LemniscateExponentConditional
open LemniscateAnalytic LemniscateAnalyticRowData LemniscateAnalyticRemainder
open LemniscateTranslatedDeterminant LemniscateDisplacement LemniscateSameMinorBound
open LemniscateClearedRowTaylor

def directRemainder {ν cost : ℝ} (d : ScalarData ν cost) (q : Fin d.B.m → ℕ) (H : ℝ) : ℝ :=
  fixedCost * (d.B.K : ℝ) / H + Collision.collisionRemainder (Fintype.card (Row d q H)) H +
    Real.log (tagCount q H : ℝ) / H

theorem tendsto_directRemainder {ν cost : ℝ} (d : ScalarData ν cost) (q : Fin d.B.m → ℕ)
    (hq : ∀ i, 2 ≤ q i) : Tendsto (directRemainder d q) atTop (𝓝 0) := by
  change Tendsto (fun H => fixedCost * (d.B.K : ℝ) / H +
    Collision.collisionRemainder (Fintype.card (Row d q H)) H +
      Real.log (tagCount q H : ℝ) / H) atTop (𝓝 0)
  simpa only [id_eq, add_zero] using
    ((tendsto_id.const_div_atTop (fixedCost * (d.B.K : ℝ))).add
      (tendsto_collisionRemainder d q hq)).add (tendsto_log_tagCount_div q hq)

/-- The scalar data use the exponent of the parameter gap. The displacement
cost uses the actual exponent of the approximations. -/
def directCost {nuEff cost : ℝ} (d : ScalarData nuEff cost) (nu wmin : ℝ) : ℝ :=
  fixedCost * (d.B.K : ℝ) / (d.B.w0 : ℝ) + Real.log 2 / (d.B.v0 : ℝ) +
    (nu + Real.log (fixedWeightCost * (d.B.K : ℝ))) / wmin

/-- At the distinguished embedding, the displacement is measured from Ω. -/
theorem direct_log_det_le {nuEff cost : ℝ} (nu : ℝ) (hnu : 0 ≤ nu)
    (d : ScalarData nuEff cost) (z : Fin d.B.m → ℝ) (q : Fin d.B.m → ℕ)
    (wmin : ℝ) (hq : ∀ i, 2 ≤ q i) (hmin : 0 < wmin)
    (hwmin : ∀ i, wmin ≤ MatrixArithmetic.logWeights q i)
    (herr : ∀ i, |Lemniscate.Omega - z i| ≤ (q i : ℝ) ^ (-nu))
    (J S : ℕ) (hJ : 0 < J) (hS : (J : ℝ) ≤ (S : ℝ) * (d.B.v0 : ℝ))
    (selection : Row d q J → Column d q J)
    (hdet : (jetMinor d q J S (gridCenters (fun i => (z i : ℂ))) selection).det ≠ 0) :
    Real.log ‖(jetMinor d q J S (gridCenters (fun i => (z i : ℂ))) selection).det‖ /
      (rowCount d q J * (J : ℝ)) ≤
      directCost d nu wmin + directRemainder d q J +
        max (-collisionRate d q J)
          (-nu * ((d.P.A : ℝ) * (1 - d.P.eta) - mean d q J)) := by
  classical
  let H : ℝ := J
  let M := jetMinor d q H S (gridCenters (fun i => (z i : ℂ))) selection
  let l (j : Fin (d.N ^ 2)) := (Lemniscate.Omega : ℂ) * LemniscateDeterminant.gaussianCenter d.N j
  let A := chartMinor d q H (gridCenters (fun i => (z i : ℂ))) l selection
  have htransfer := norm_jetMinor_le_chartMinor d q hq J S hS
    (gridCenters (fun i => (z i : ℂ))) l (grid_shift_mem_lattice d.N)
    (fun j => omegaInverseConstant_bound d.N (LemniscateDeterminant.gridEquiv d.N j)) selection
  have hH : 0 < H := by
    change (0 : ℝ) < (J : ℝ)
    exact_mod_cast hJ
  have hN := gridSide_one_le d
  have hnr : (1 : ℝ) ≤ d.N := by exact_mod_cast hN
  have hrows := row_card_pos d q H hq hH
  have hU := omegaInverseConstant_one_le
  have hUp : 0 < omegaInverseConstant := lt_of_lt_of_le zero_lt_one hU
  have hcleared : A.det ≠ 0 := by
    intro hz
    rw [hz, norm_zero, mul_zero] at htransfer
    exact hdet (norm_eq_zero.mp (le_antisymm htransfer (norm_nonneg _)))
  let delta (r : Row d q H) (i : Fin d.B.m) :=
    gridCenters (fun i => (z i : ℂ)) r.1 i - l r.1
  have hdelta : ∀ r i, ‖delta r i‖ ≤
      Real.exp ((Real.log (Real.sqrt 2 * d.N) + nu) - nu * MatrixArithmetic.logWeights q i) := by
    intro r i
    have hpos : 0 < Real.sqrt 2 * (d.N : ℝ) :=
      mul_pos (Real.sqrt_pos.2 (by norm_num)) (by exact_mod_cast (by omega : 0 < d.N))
    have he : delta r i =
        LemniscateDeterminant.gaussianCenter d.N r.1 * ((z i - Lemniscate.Omega : ℝ) : ℂ) := by
      simp only [delta, gridCenters, l, Complex.ofReal_sub]
      ring
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have hg := LemniscateGrid.norm_point_le_sqrt_two_mul (rowGrid d q H r)
    calc
      _ ≤ (Real.sqrt 2 * d.N) * (q i : ℝ) ^ (-nu) :=
        mul_le_mul hg (herr i) (abs_nonneg _) hpos.le
      _ ≤ (Real.sqrt 2 * d.N) * (Real.exp nu * Real.exp
          (-nu * MatrixArithmetic.logWeights q i)) :=
        mul_le_mul_of_nonneg_left (rpow_neg_le_exp_ceil_log nu hnu (by have := hq i; omega))
          hpos.le
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hpos, neg_mul]; ring
  have ha := displaced_determinant_log_bound hrows hN basePoint
    (Nat.ceil (H/(d.B.w0 : ℝ))) (rowGrid d q H) (rowOrder d q H)
    (fun c => LemniscateDeterminant.xDegree (selection c))
    (fun c => LemniscateDeterminant.yDegree (selection c))
    (fun c => LemniscateDeterminant.additiveDegree (selection c))
    (MatrixArithmetic.logWeights q) H (Real.log (Real.sqrt 2*d.N)+nu) nu wmin
    d.B.v0 d.P.A d.P.eta (mean d q H) (rowBeta d q H) delta
    hH (gridDelta_cost_nonneg nu hN hnu) hnu hmin hwmin
    (by exact_mod_cast d.P.A_pos.le) d.P.eta_pos.le
    (fun c => source_pole_le d q H hq (selection c))
    (fun c => source_additive_weight_le d q H hq (selection c))
    (row_order_sum_le d q H hq) hdelta (row_weight_sum_eq_mean d q H hq hH) hcleared
  have ht := normalized_log_le_of_norm_bound
    M.det A.det
    omegaInverseConstant H (Nat.ceil (H/(d.B.w0 : ℝ))) (Fintype.card (Row d q H))
    hdet hcleared hUp hH hrows htransfer
  have hw0 : 0 < (d.B.w0 : ℝ) := by exact_mod_cast d.B.w0_pos
  have hb := final_holomorphic_budget basePoint (nu := nu) hU hH hw0 hmin hnr
  have hK : (d.N : ℝ)^2 = (d.B.K : ℝ) := by exact_mod_cast d.square.symm
  rw [hK] at hb
  change Real.log ‖A.det‖ / (rowCount d q H*H) ≤ _ at ha
  have hc : -(Real.log 2/4)*d.P.eta^2*(Fintype.card (Row d q H) : ℝ)/
      (H*(realWeightedSimplex (MatrixArithmetic.logWeights q) ((d.P.A : ℝ)*H)).card) =
      -collisionRate d q H := by
    unfold collisionRate collisionConstant rowCount MatrixCounting.lowIndexCount
    ring
  rw [hc] at ha
  unfold directCost directRemainder fixedCost fixedWeightCost tagCount
  change Real.log ‖M.det‖/(rowCount d q H*H) ≤ _ at ht
  change Real.log ‖M.det‖ / (rowCount d q H * H) ≤ _
  simp only [rowCount] at ha ht ⊢
  apply ht.trans
  apply (add_le_add ha (le_refl (((Nat.ceil (H/(d.B.w0 : ℝ)) : ℝ)/H)*
    Real.log omegaInverseConstant))).trans
  convert! (add_le_add hb (le_refl (Real.log 2/(d.B.v0 : ℝ) +
    Collision.collisionRemainder (Fintype.card (Row d q H)) H +
    max (-collisionRate d q H) (-nu*((d.P.A : ℝ)*(1-d.P.eta)-mean d q H)) +
    Real.log ((MatrixTranslation.transverseIndices (MatrixArithmetic.logWeights q) H).card : ℝ)/H)))
    using 1 <;> (ring_nf <;> rfl)


end LemniscateDyadic.Quadratic

noncomputable section

namespace LemniscateDyadic.Quadratic

open scoped BigOperators Topology
open Filter QuadraticPi OAI.PiExponent
open LemniscateDataConstruction LemniscateExponentConditional
open LemniscateAnalyticRemainder LemniscateAnalyticRowData LemniscateTranslatedDeterminant

def conjugateRemainder {ν cost : ℝ} (d : ScalarData ν cost)
    (q : Fin d.B.m → ℕ) (H : ℝ) : ℝ :=
  conjugatePoleCost / H + Real.log (rowCount d q H) / H

theorem tendsto_conjugateRemainder {ν cost : ℝ} (d : ScalarData ν cost)
    (q : Fin d.B.m → ℕ) (hq : ∀ i, 2 ≤ q i) :
    Tendsto (conjugateRemainder d q) atTop (𝓝 0) := by
  have h : Tendsto (fun H => (Real.log 2 / 4 - Real.log (1 - Collision.collisionRatio)) / H)
      atTop (𝓝 0) := tendsto_id.const_div_atTop _
  have hc := (tendsto_collisionRemainder d q hq).sub h
  have hr : (fun H => Collision.collisionRemainder (Fintype.card (Row d q H)) H -
      (Real.log 2 / 4 - Real.log (1 - Collision.collisionRatio)) / H) =
      fun H => Real.log (rowCount d q H) / H := by
    funext H
    unfold Collision.collisionRemainder rowCount
    ring
  rw [hr] at hc
  change Tendsto (fun H => conjugatePoleCost / H + Real.log (rowCount d q H) / H) atTop (𝓝 0)
  simpa only [sub_zero, add_zero, id_eq] using
    (tendsto_id.const_div_atTop conjugatePoleCost).add hc

/-- Arithmetic and unshifted local chart costs, with both copies of the
logarithm truncation denominator included. -/
def lowerCost {ν cost : ℝ} (d : ScalarData ν cost)
    (q : Fin d.B.m → ℕ) (wmin : ℝ) : ℝ :=
  2 * (Arithmetic.lcmConstant * (1 / (d.B.theta : ℝ)) * d.B.m / (d.B.v0 : ℝ) +
    Arithmetic.lcmConstant * ∑ i, 1 / MatrixArithmetic.logWeights q i) +
    conjugatePoleCost / (d.B.w0 : ℝ) + Real.log 2 / (d.B.v0 : ℝ) +
      Real.log (gridCost d.N) / wmin

private theorem degree_nonneg_of_det_ne_zero {ν cost : ℝ} (d : ScalarData ν cost)
    (q : Fin d.B.m → ℕ) (H : ℝ) (S : ℕ) (c : GridCenters d.N d.B.m)
    (sel : Row d q H → Column d q H) (hne : (jetMinor d q H S c sel).det ≠ 0) :
    ∀ i, 0 ≤ totalDegree beta (alpha sel) i := by
  classical
  rw [Matrix.det_apply] at hne
  have hterm : ∃ σ : Equiv.Perm (Row d q H),
      σ.sign • (∏ j, jetMinor d q H S c sel (σ j) j) ≠ 0 := by
    by_contra! hz
    exact hne (Finset.sum_eq_zero fun σ _ => hz σ)
  obtain ⟨σ, hσ⟩ := hterm
  have hs (j : Row d q H) : jetMinor d q H S c sel (σ j) j ≠ 0 := by
    intro hz
    have hh : (∏ i, jetMinor d q H S c sel (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hz
    rw [hh, smul_zero] at hσ
    exact hσ rfl
  have hb (j : Row d q H) (i : Fin d.B.m) : beta (σ j) i ≤ alpha sel j i := by
    by_contra! h
    apply hs j
    rw [jetMinor_apply, entry, Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
    simp [Nat.choose_eq_zero_of_lt h]
  intro i
  unfold totalDegree
  apply sub_nonneg.mpr
  calc
    _ = ∑ j, (beta (σ j) i : ℝ) := (Equiv.sum_comp σ (fun r => (beta r i : ℝ))).symm
    _ ≤ _ := Finset.sum_le_sum (fun j _ => by exact_mod_cast hb j i)

theorem selected_log_det_lower {ν cost : ℝ} (d : ScalarData ν cost)
    (q : Fin d.B.m → ℕ) (hq : ∀ i, 2 ≤ q i)
    (x y : Fin d.B.m → IntSqrtTwo) (hy : ∀ i, y i ≠ 0)
    (hh : ∀ i, coordinateHeight (x i) (y i) ≤ q i)
    (wmin : ℝ) (hmin : 0 < wmin) (hw : ∀ i, wmin ≤ MatrixArithmetic.logWeights q i)
    (H S : ℕ) (hH : 0 < H) (hS : (H : ℝ) ≤ (S : ℝ) * (d.B.v0 : ℝ))
    (sel : Row d q H → Column d q H)
    (hne : (jetMinor d q H S (gridCenters fun i =>
      (quotientValue (x i) (y i) : ℂ)) sel).det ≠ 0) :
    -1 + mean d q H - (lowerCost d q wmin + conjugateRemainder d q H) ≤
      Real.log ‖(jetMinor d q H S (gridCenters fun i =>
        (quotientValue (x i) (y i) : ℂ)) sel).det‖ / (rowCount d q H * H) := by
  classical
  let A := jetMinor d q H S (gridCenters fun i => (quotientValue (x i) (y i) : ℂ)) sel
  let B := jetMinor d q H S (gridCenters fun i => (conjugateValue (x i) (y i) : ℂ)) sel
  let t := MatrixArithmetic.truncationOrders q (1 / (d.B.theta : ℝ)) d.B.v0
  let P := MatrixArithmetic.denominator q t H
  let M := rowCount d q H
  let J := totalDegree beta (alpha sel)
  have hR : 0 < (H : ℝ) := by exact_mod_cast hH
  have hM : 0 < M := by
    change (0 : ℝ) < (Fintype.card (Row d q H) : ℝ)
    exact_mod_cast row_card_pos d q H hq hR
  have hP : 0 < P := MatrixArithmetic.denominator_pos q t H
  have hyv (i) : realEmbedding (y i) ≠ 0 := fun h =>
    hy i (realEmbedding_injective (h.trans (map_zero realEmbedding).symm))
  have hyc (i) : realConjugate (y i) ≠ 0 := fun h =>
    hy i (realConjugate_injective (h.trans (map_zero realConjugate).symm))
  have h₁ (i) : ((realEmbedding (y i) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hyv i
  have h₂ (i) : ((realConjugate (y i) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hyc i
  obtain ⟨z, hz⟩ := integral_minor d q hq H S x y sel
  have hEz := hz complexEmbedding complexEmbedding_gridInteger
    (fun i => by rw [complexEmbedding_includeReal]; exact h₁ i)
  have hCz := hz complexConjugate complexConjugate_gridInteger
    (fun i => by rw [complexConjugate_includeReal]; exact h₂ i)
  simp only [complexEmbedding_includeReal, complexConjugate_includeReal,
    ← Complex.ofReal_div] at hEz hCz
  change complexEmbedding z = (P : ℂ) ^ Fintype.card (Row d q H) *
    (scale beta (alpha sel) (fun i => (realEmbedding (y i) : ℂ)) A).det at hEz
  change complexConjugate z = (P : ℂ) ^ Fintype.card (Row d q H) *
    (scale beta (alpha sel) (fun i => (realConjugate (y i) : ℂ)) B).det at hCz
  have scaled_ne_zero (v : Fin d.B.m → ℂ) (hv : ∀ i, v i ≠ 0)
      {C : Matrix (Row d q H) (Row d q H) ℂ} (hc : C.det ≠ 0) :
      (scale beta (alpha sel) v C).det ≠ 0 := by
    rw [det_scale]
    exact mul_ne_zero (div_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun _ _ => Finset.prod_ne_zero_iff.mpr fun i _ =>
        pow_ne_zero _ (hv i))
      (Finset.prod_ne_zero_iff.mpr fun _ _ => Finset.prod_ne_zero_iff.mpr fun i _ =>
        pow_ne_zero _ (hv i))) hc
  have hPC : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hE : complexEmbedding z ≠ 0 := by
    rw [hEz]
    exact mul_ne_zero (pow_ne_zero _ hPC) (scaled_ne_zero _ h₁ hne)
  have hnz : z ≠ 0 := fun h => hE (by simp [h])
  have hC : complexConjugate z ≠ 0 := fun h =>
    hnz (complexConjugate_injective (h.trans (map_zero complexConjugate).symm))
  have hB : B.det ≠ 0 := by
    intro h
    apply hC
    rw [hCz, det_scale, h, mul_zero, mul_zero]
  have hlog (v : Fin d.B.m → ℂ) (hv : ∀ i, v i ≠ 0)
      {C : Matrix (Row d q H) (Row d q H) ℂ} (hc : C.det ≠ 0) :
      Real.log ‖(P : ℂ) ^ Fintype.card (Row d q H) * (scale beta (alpha sel) v C).det‖ =
        M * Real.log P + (Real.log ‖C.det‖ + ∑ i, J i * Real.log ‖v i‖) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP,
      Real.log_mul (pow_ne_zero _ hP.ne') (norm_ne_zero_iff.mpr (scaled_ne_zero v hv hc)),
      Real.log_pow, log_norm_det_scale _ _ _ _ hv hc]
    rfl
  have hnorm := Real.log_nonneg (one_le_norm_mul_conjugate hnz)
  rw [Real.log_mul (norm_ne_zero_iff.mpr hE) (norm_ne_zero_iff.mpr hC), hEz, hCz,
    hlog _ h₁ hne, hlog _ h₂ hB] at hnorm
  have hconj := unshifted_log_det_le d q hq wmin hmin hw H S hH hS
    (fun i => (conjugateValue (x i) (y i) : ℂ)) sel hB
  change Real.log ‖B.det‖ ≤ _ at hconj
  have hJ := degree_nonneg_of_det_ne_zero d q (H : ℝ) S _ sel hne
  have hheight (i) : |realEmbedding (y i)| * |realConjugate (y i)| *
      max 1 |conjugateValue (x i) (y i)| ≤ coordinateHeight (x i) (y i) := by
    unfold conjugateValue coordinateHeight
    rw [abs_div, mul_assoc, mul_max_of_nonneg _ _ (abs_nonneg (realConjugate (y i))),
      mul_one, mul_div_cancel₀ _ (abs_ne_zero.mpr (hyc i)),
      max_comm |realConjugate (y i)| |realConjugate (x i)|]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (le_trans (abs_nonneg _) (le_max_left _ _))
  have hcost : (∑ i, J i * (Real.log |realEmbedding (y i)| +
      Real.log |realConjugate (y i)| + Real.log (max 1 |conjugateValue (x i) (y i)|))) ≤
      ∑ i, J i * MatrixArithmetic.logWeights q i := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hJ i)
    have hpos : 0 < |realEmbedding (y i)| * |realConjugate (y i)| *
        max 1 |conjugateValue (x i) (y i)| := by
      exact mul_pos (mul_pos (abs_pos.mpr (hyv i)) (abs_pos.mpr (hyc i)))
        (zero_lt_one.trans_le (le_max_left _ _))
    rw [← Real.log_mul (abs_ne_zero.mpr (hyv i)) (abs_ne_zero.mpr (hyc i)),
      ← Real.log_mul (mul_ne_zero (abs_ne_zero.mpr (hyv i)) (abs_ne_zero.mpr (hyc i)))
        (zero_lt_one.trans_le (le_max_left _ _)).ne']
    exact (Real.log_le_log hpos ((hheight i).trans (hh i))).trans (Nat.le_ceil _)
  have hwgt : ∑ i, J i * MatrixArithmetic.logWeights q i ≤ M * H * (1 - mean d q H) := by
    have he (η : Row d q H → Fin d.B.m → ℕ) :
        (∑ i, (∑ j, (η j i : ℝ)) * MatrixArithmetic.logWeights q i) =
        ∑ j, ∑ i, MatrixArithmetic.logWeights q i * (η j i : ℝ) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_comm]
    have ha : (∑ j : Row d q H, ∑ i, MatrixArithmetic.logWeights q i *
        (alpha sel j i : ℝ)) ≤ M * H := by
      calc
        _ ≤ ∑ _j : Row d q H, (H : ℝ) := Finset.sum_le_sum
          (fun j _ => source_additive_weight_le d q H hq (sel j))
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; rfl
    have hb := row_weight_sum_eq_mean d q H hq hR
    simp only [indexWeight, MatrixTranslationBounds.weight, rowBeta,
      InterpolationMatrix.exponentVector_apply] at hb
    simp only [J, totalDegree, sub_mul, Finset.sum_sub_distrib, he]
    change (∑ j : Row d q H, ∑ i, MatrixArithmetic.logWeights q i * (beta j i : ℝ)) =
      M * H * mean d q H at hb
    linarith only [ha, hb]
  have hPl := MatrixArithmetic.log_denominator_le (q := q) (1 / (d.B.theta : ℝ))
    (d.B.v0 : ℝ) H (by have := d.B.theta_pos; positivity)
    (by exact_mod_cast d.B.v0_pos) hR (fun i => MatrixArithmetic.ceil_log_weight_pos (hq i))
  have hPl' := mul_le_mul_of_nonneg_left hPl (show 0 ≤ 2 * M by positivity)
  change Real.log ‖A.det‖ / (M * H) ≥ _
  apply (le_div_iff₀ (mul_pos hM hR)).mpr
  simp only [Complex.norm_real, Real.norm_eq_abs] at hnorm hconj
  simp only [mul_add, Finset.sum_add_distrib] at hcost
  unfold lowerCost conjugateRemainder
  dsimp only [P, t] at hnorm
  nlinarith only [hnorm, hconj, hcost, hwgt, hPl']

end LemniscateDyadic.Quadratic

noncomputable section

namespace LemniscateDyadic.Quadratic

open scoped BigOperators
open QuadraticPi OAI.PiExponent MvPowerSeries FormalLogTruncation JetGeometry
open LemniscateDataConstruction LemniscateExponentConditional
open LemniscateInterpolationMatrix LemniscateLogJetDeterminant LemniscateJetDeterminant
open SeparatedWeightPA

theorem cofinal_jetMinors {ν cost : ℝ} (d : ScalarData ν cost) :
    ∃ T : Thresholds d.B.m, ∀ (q : Fin d.B.m → ℕ) (c : GridCenters d.N d.B.m),
      (∀ i, 2 ≤ q i) → AboveThresholds T (rationalLogWeights q) →
      CoordinatewiseDistinct c → ∀ L : ℕ, ∃ H : ℕ, L ≤ H ∧ 0 < H ∧
        ∃ S : ℕ, (H : ℝ) ≤ (S : ℝ) * (d.B.v0 : ℝ) ∧
          ∃ sel : Row d q H → Column d q H, Function.Injective sel ∧
            (jetMinor d q H S c sel).det ≠ 0 := by
  classical
  let B := d.B
  obtain ⟨T, hT⟩ := LemniscateGlobalInterpolation.ellipticSeparatedWeightPA B
  refine ⟨T, fun q c hq hsep hc L => ?_⟩
  let w := rationalLogWeights q
  let v := LemniscateAnalyticRowData.rationalJetWeights d q
  obtain ⟨D, hD, hD'⟩ := hT w hsep
  obtain ⟨H₀, hH₀⟩ := hD' (fun j : Fin B.K => c (Fin.cast d.square j))
    (fun i => (hc i).comp (Fin.cast_injective d.square))
  obtain ⟨H, hLH, hHH, hdiv⟩ := exists_large_multiple D H₀ (max L 1) hD
  let S : ℕ := ⌈(H : ℚ) / B.v0⌉₊
  have hS : (H : ℚ) ≤ (S : ℚ) * B.v0 :=
    (div_le_iff₀ B.v0_pos).mp (Nat.le_ceil _)
  have hS' : (H : ℝ) ≤ (S : ℝ) * (B.v0 : ℝ) := by exact_mod_cast hS
  have hv := LemniscateAnalyticRowData.rationalJetWeights_pos d q hq
  have hcast := LemniscateAnalyticRowData.rationalJetWeights_cast d q
  have hshort := LemniscateAnalyticRowData.rationalJetWeights_logOrder_le d q hq
  let P := LemniscateInterpolation.WeightedPolynomials B w H
  have hf : Function.Surjective (fun p : P => fun j =>
      JetGeometry.rationalCoefficientPacket v (H : ℚ) (LemniscateInterpolation.formalJet (c j) p.val)) := by
    intro z
    obtain ⟨p, hp⟩ := hH₀ H hHH hdiv (fun j => z (Fin.cast d.square j))
    refine ⟨p, ?_⟩
    funext j
    simpa [LemniscateInterpolation.packetMap, v, w,
      LemniscateAnalyticRowData.rationalJetWeights] using congrFun hp (Fin.cast d.square.symm j)
  have ht := (formal_packets_surjective_iff_truncated v (fun i => (hv i).le) (H : ℚ)
    S hS _ hshort c (fun p : P => p.val)).mp hf
  let M : Matrix (Row d q H) (Column d q H) ℂ := fun r j =>
    coeff (InterpolationMatrix.exponentVector r.2.val)
      (truncatedJet S (c r.1) (LemniscateDeterminant.localLogOrders
        q (1 / (B.theta : ℝ)) B.v0)
        (MvPolynomial.monomial (InterpolationMatrix.exponentVector j.val.val) 1))
  have hsurj : Function.Surjective M.mulVecLin := by
    intro y
    let e' := integralRowEquiv d q hq H
    obtain ⟨p, hp⟩ := ht (fun j a => y (e' (j, a)))
    let x : Column d q H → ℂ := fun j => p.val.coeff (InterpolationMatrix.exponentVector j.val.val)
    have hx : columnPolynomial B.w0 (MatrixArithmetic.logWeights q) H x = p.val :=
      LemniscateWeightedBasis.sum_monomial_coeff_eq B.w0 (H : ℝ)
        (MatrixArithmetic.logWeights q) (by exact_mod_cast B.w0_pos)
        (fun i => MatrixArithmetic.ceil_log_weight_pos (hq i)) p.val
        (fun a ha => (p.property a ha).1)
        (by simpa only [w, rationalLogWeights_cast, Rat.cast_natCast] using
          LemniscateWeightedBasis.weightedPolynomials_real_degree B w H p)
    refine ⟨x, ?_⟩
    funext r
    obtain ⟨⟨j, a⟩, rfl⟩ := e'.surjective r
    rw [← congrFun (congrFun hp j) a]
    change M.mulVecLin x (e' (j, a)) = coeff a.val (truncatedJet S (c j)
      (LemniscateDeterminant.localLogOrders q (1 / (B.theta : ℝ)) B.v0) p.val)
    rw [← hx]
    have hr : (e' (j, a)).1 = j := rfl
    have ha : InterpolationMatrix.exponentVector (e' (j, a)).2.val = a.val := by
      exact FormalMatrixBridge.exponentVector_coe _
    change (∑ k, M (e' (j, a)) k * x k) = _
    simp only [M, hr, ha, columnPolynomial, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [show MvPolynomial.monomial _ (x k) =
      x k • MvPolynomial.monomial (InterpolationMatrix.exponentVector k.val.val) 1 by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
    simp only [map_smul, smul_eq_mul, mul_comm]
  obtain ⟨sel, hsel, hdet⟩ := InterpolationMatrix.exists_full_row_minor_of_surjective M hsurj
  exact ⟨H, (le_max_left L 1).trans hLH, (le_max_right L 1).trans hLH, S, hS', sel, hsel, hdet⟩

/-- Choose from an unbounded family while satisfying all successive EPA thresholds. -/
theorem exists_height_tuple {U : Type*} (defaultValue : U) (m : ℕ) (T : Thresholds m) (X : ℝ)
    (Good : U → ℕ → Prop) (hgood : ∀ Q : ℕ, ∃ p q, Q ≤ q ∧ Good p q) :
    ∃ (p : Fin m → U) (q : Fin m → ℕ),
      (∀ i, 2 ≤ q i ∧ Good (p i) (q i)) ∧
      AboveThresholds T (LemniscateInterpolationMatrix.rationalLogWeights q) ∧
      (∀ i, X < MatrixArithmetic.logWeights q i) := by
  obtain ⟨R, hXR, _⟩ := exists_rat_btwn (lt_add_one X)
  let T' : Thresholds m := fun i previous => max (T i previous) R
  have hchoose (Y : ℝ) :
      ∃ (p : U) (q : ℕ), 2 ≤ q ∧ Good p q ∧
        Y < MatrixArithmetic.logWeights (fun _ : Fin 1 => q) 0 := by
    obtain ⟨Q, hQ⟩ := exists_nat_gt (Real.exp Y)
    obtain ⟨p, q, hq, hp⟩ := hgood (max 2 Q)
    have h2 := (le_max_left _ _).trans hq
    have hlog : Y < Real.log (q : ℝ) := by
      have hQq : (Q : ℝ) ≤ q := by exact_mod_cast (le_max_right _ _).trans hq
      simpa using Real.log_lt_log (Real.exp_pos Y) (hQ.trans_le hQq)
    exact ⟨p, q, h2, hp, hlog.trans_le (Nat.le_ceil _)⟩
  let next (k : ℕ) (prev : Fin k → U × ℕ) : U × ℕ :=
    if hk : k < m then
      let Y := (T' ⟨k, hk⟩ (fun j => ⌈Real.log ((prev j).2 : ℝ)⌉₊) : ℝ)
      let p := (hchoose Y).choose
      let q := (hchoose Y).choose_spec.choose
      (p, q)
    else (defaultValue, 0)
  let seq : ℕ → U × ℕ := Nat.lt_wfRel.wf.fix (fun k f => next k (fun j => f j j.isLt))
  let p (i : Fin m) := (seq i).1
  let q (i : Fin m) := (seq i).2
  have hseq (i : Fin m) :
      2 ≤ q i ∧ Good (p i) (q i) ∧
      (T' i (fun j => LemniscateInterpolationMatrix.rationalLogWeights q
        ⟨j, j.isLt.trans i.isLt⟩) : ℝ) < MatrixArithmetic.logWeights q i := by
    have hs : seq i = next i (fun j => seq j) := by
      dsimp only [seq]
      rw [WellFounded.fix_eq]
    have ht (j : Fin i.val) :
        LemniscateInterpolationMatrix.rationalLogWeights q ⟨j, j.isLt.trans i.isLt⟩ =
          (⌈Real.log ((seq j).2 : ℝ)⌉₊ : ℚ) := rfl
    simp_rw [ht]
    dsimp only [p, q, MatrixArithmetic.logWeights]
    rw [hs]
    simpa only [next, dite_eq_left i.isLt, MatrixArithmetic.logWeights] using
      (hchoose (T' i (fun j => (⌈Real.log ((seq j).2 : ℝ)⌉₊ : ℚ)) : ℝ)).choose_spec.choose_spec
  refine ⟨p, q, fun i => ⟨(hseq i).1, (hseq i).2.1⟩,
    ⟨fun i => ?_, fun i => ?_⟩, fun i => ?_⟩
  · have hpos := MatrixArithmetic.ceil_log_weight_pos (hseq i).1
    change (0 : ℚ) < (⌈Real.log (q i : ℝ)⌉₊ : ℚ)
    exact_mod_cast (show 0 < (⌈Real.log (q i : ℝ)⌉₊ : ℝ) from hpos)
  · let w := LemniscateInterpolationMatrix.rationalLogWeights q
    have ht : (T' i (previousWeights w i) : ℝ) < ((w i : ℚ) : ℝ) := by
      change _ < ((LemniscateInterpolationMatrix.rationalLogWeights q i : ℚ) : ℝ)
      rw [LemniscateInterpolationMatrix.rationalLogWeights_cast]
      exact (hseq i).2.2
    have hr : T' i (previousWeights w i) < w i := by exact_mod_cast ht
    exact (show T i (previousWeights w i) ≤ T' i (previousWeights w i) from
      le_max_left _ _).trans_lt hr
  · have hR : (R : ℝ) ≤ (T' i (fun j => LemniscateInterpolationMatrix.rationalLogWeights q
        ⟨j, j.isLt.trans i.isLt⟩) : ℝ) := by exact_mod_cast (le_max_right _ _)
    exact hXR.trans (hR.trans_lt (hseq i).2.2)

end LemniscateDyadic.Quadratic

noncomputable section

namespace LemniscateDyadic

open scoped BigOperators Topology
open Filter QuadraticPi OAI.PiExponent SeparatedWeightPA
open LemniscateDataConstruction LemniscateExponentConditional LemniscateSameMinorBound
open Quadratic

namespace Quadratic

private def combinedPoleCost : ℝ := fixedCost + conjugatePoleCost

private theorem combinedPoleCost_nonneg : 0 ≤ combinedPoleCost :=
  add_nonneg fixedCost_nonneg conjugatePoleCost_nonneg

private theorem exists_combined_margin {ν : ℝ} (hν : 2 < ν)
    (d : ScalarData ν combinedPoleCost) :
    ∃ X : ℝ, 0 < X ∧ ∀ q : Fin d.B.m → ℕ,
      (∀ i, X ≤ MatrixArithmetic.logWeights q i) →
      lowerCost d q X + directCost d ν X < 3 * LemniscateParameterMargin.budget d.P := by
  have hK : (1 : ℝ) ≤ d.B.K := by exact_mod_cast d.B.K_pos
  have hw0 : 0 < (d.B.w0 : ℝ) := by exact_mod_cast d.B.w0_pos
  have hlog : 0 ≤ Real.log (fixedWeightCost * (d.B.K : ℝ)) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le fixedWeightCost_one_le hK)
  let s := ν + Real.log (fixedWeightCost * (d.B.K : ℝ)) + Real.log (gridCost d.N)
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith [Real.log_nonneg (gridCost_one_le d.N)]
  obtain ⟨X, hX, hm⟩ := exists_uniform_weight_error_margin d.B.m
    (2 * Arithmetic.lcmConstant) s (LemniscateParameterMargin.budget d.P)
    (by positivity [Arithmetic.lcmConstant_pos]) hs (LemniscateParameterMargin.budget_pos d.P)
  refine ⟨X + 1, by linarith, fun q hw => ?_⟩
  have hsmall := hm (X + 1) (MatrixArithmetic.logWeights q) (by linarith) hw
  have hlarge := d.initial_margin
  have hp := div_le_div_of_nonneg_right
    (le_mul_of_one_le_right conjugatePoleCost_nonneg hK) hw0.le
  have hpc : 0 ≤ combinedPoleCost * (d.B.K : ℝ) / (d.B.w0 : ℝ) := by
    exact div_nonneg (mul_nonneg combinedPoleCost_nonneg (by positivity)) hw0.le
  change ((Arithmetic.lcmConstant / (d.B.theta : ℝ)) * (d.B.m : ℝ) + Real.log 2) /
      (d.B.v0 : ℝ) + combinedPoleCost * (d.B.K : ℝ) / (d.B.w0 : ℝ) <
        LemniscateParameterMargin.budget d.P at hlarge
  unfold lowerCost directCost combinedPoleCost at *
  dsimp only [s] at hsmall
  ring_nf at hsmall hlarge hp hpc ⊢
  linarith only [hsmall, hlarge, hp, hpc]

private theorem no_unbounded_pairs (ν : ℝ) (hν : 2 < ν)
    (hbad : ∀ Q : ℕ, ∃ (x y : IntSqrtTwo) (q : ℕ),
      Q ≤ q ∧ y ≠ 0 ∧ quotientValue x y ≠ 0 ∧ coordinateHeight x y ≤ q ∧
        |Lemniscate.Omega - quotientValue x y| ≤ (q : ℝ) ^ (-ν)) : False := by
  classical
  obtain ⟨d⟩ := LemniscateDataConstruction.exists_scalarData ν combinedPoleCost hν combinedPoleCost_nonneg
  obtain ⟨T, hT⟩ := cofinal_jetMinors d
  obtain ⟨X, hX, hX'⟩ := exists_combined_margin hν d
  let Good (p : IntSqrtTwo × IntSqrtTwo) (q : ℕ) :=
    p.2 ≠ 0 ∧ quotientValue p.1 p.2 ≠ 0 ∧ coordinateHeight p.1 p.2 ≤ q ∧
      |Lemniscate.Omega - quotientValue p.1 p.2| ≤ (q : ℝ) ^ (-ν)
  have hg (Q : ℕ) : ∃ p q, Q ≤ q ∧ Good p q := by
    obtain ⟨x, y, q, hq, h⟩ := hbad Q
    exact ⟨(x, y), q, hq, h⟩
  obtain ⟨p, q, hp, hw, hwmin⟩ := exists_height_tuple (0, 0) d.B.m T X Good hg
  have hq (i) := (hp i).1
  have happ (i) := (hp i).2.2.2.2
  let c : GridCenters d.N d.B.m := gridCenters (fun i => (quotientValue (p i).1 (p i).2 : ℂ))
  have hc : CoordinatewiseDistinct c := by
    intro i j k h
    apply LemniscateDeterminant.gaussianCenter_injective d.N
    apply mul_right_cancel₀ (show ((quotientValue (p i).1 (p i).2 : ℝ) : ℂ) ≠ 0 by
      exact_mod_cast (hp i).2.2.1)
    exact h
  let e := fun H => directRemainder d q H + conjugateRemainder d q H
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, add_zero] using (tendsto_directRemainder d q hq).add
      (tendsto_conjugateRemainder d q hq)
  have hcost := hX' q (fun i => (hwmin i).le)
  have hgap : lowerCost d q X + directCost d ν X <
      ν * ((d.P.A : ℝ) * (1 - d.P.eta) - (d.B.theta : ℝ)) - (1 - (d.B.theta : ℝ)) := by
    rw [d.theta_eq]
    exact hcost.trans_le (by
      change 3 * LemniscateParameterMargin.budget d.P ≤ LemniscateParameterMargin.gap d.P
      linarith [LemniscateParameterMargin.budget_pos d.P,
        LemniscateParameterMargin.four_budget_le_gap d.P])
  have hcol : 1 + lowerCost d q X + directCost d ν X < collisionLimit d := by
    have hm := d.collision_margin
    change 3 < collisionLimit d at hm
    have hb : LemniscateParameterMargin.budget d.P ≤ 1 / 4 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith only [hcost, hm, hb]
  apply cofinal_determinant_bounds_inconsistent ν d.B.theta
    ((d.P.A : ℝ) * (1 - d.P.eta)) (lowerCost d q X) (directCost d ν X)
    (collisionLimit d) (mean d q) e (collisionRate d q) (by linarith) hgap hcol
    he (tendsto_collisionRate d q hq) (mean_bounds d q hq)
  intro L
  obtain ⟨H, hLH, hH, S, hS, sel, _, hdet⟩ := hT q c hq hw hc L
  let t := Real.log ‖(jetMinor d q H S c sel).det‖ / (rowCount d q H * H)
  have hl : -1 + mean d q H - (lowerCost d q X + conjugateRemainder d q H) ≤ t :=
    selected_log_det_lower d q hq (fun i => (p i).1) (fun i => (p i).2)
      (fun i => (hp i).2.1) (fun i => (hp i).2.2.2.1) X hX (fun i => (hwmin i).le) H S hH hS sel hdet
  have hu := direct_log_det_le ν (by linarith) d
    (fun i => quotientValue (p i).1 (p i).2) q X hq hX (fun i => (hwmin i).le)
    happ H S hH hS sel hdet
  refine ⟨H, hLH, hH, t + conjugateRemainder d q H, ?_, ?_⟩
  · linarith only [hl]
  · dsimp only [t, c, e] at *
    linarith only [hu]

end Quadratic

/-- The exponent-two bound in the product of the real coordinate maxima.
For coprime coordinates this product is the relative field height. -/
theorem omega_quadratic_coordinate_height :
    ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℝ, ∀ x y : IntSqrtTwo, y ≠ 0 →
      H₀ ≤ coordinateHeight x y →
      (coordinateHeight x y) ^ (-(2 + ε)) <
        |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) - quotientValue x y| := by
  intro ε hε
  by_contra! hbad
  let ν : ℝ := 2 + ε / 2
  have hν : 2 < ν := by dsimp [ν]; linarith
  have hmargin : 0 < (2 + ε) - ν := by dsimp [ν]; linarith
  have ht : Tendsto (fun t : ℝ => t ^ (-(2 + ε))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds Lemniscate.Omega_pos))
  apply no_unbounded_pairs ν hν
  intro Q
  let R := ν * Real.log 2 / ((2 + ε) - ν)
  obtain ⟨x, y, hy, hxy, he⟩ := hbad (max T (max (Q : ℝ) (max 1 (Real.exp R))))
  let H := coordinateHeight x y
  let q := ⌈H⌉₊
  have h1 : 1 ≤ H := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hxy))
  have hHp : 0 < H := zero_lt_one.trans_le h1
  have he' : |Lemniscate.Omega - quotientValue x y| ≤ H ^ (-(2 + ε)) := he
  have hne : quotientValue x y ≠ 0 := by
    intro hz
    rw [hz, sub_zero, abs_of_pos Lemniscate.Omega_pos] at he'
    exact (not_lt_of_ge he') (hT H ((le_max_left _ _).trans hxy))
  have hQ : (Q : ℝ) ≤ H := (le_max_left _ _).trans ((le_max_right _ _).trans hxy)
  refine ⟨x, y, q, ?_, hy, hne, Nat.le_ceil _, he'.trans ?_⟩
  · exact_mod_cast hQ.trans (Nat.le_ceil H)
  have hq : 0 < (q : ℝ) := hHp.trans_le (Nat.le_ceil H)
  have hq2 : (q : ℝ) ≤ 2 * H := by
    have hh := (Nat.ceil_lt_add_one hHp.le).le
    change (q : ℝ) ≤ H + 1 at hh
    linarith only [hh, h1]
  have hlog := Real.log_le_log hq hq2
  rw [Real.log_mul (by norm_num) hHp.ne'] at hlog
  have hR : R ≤ Real.log H := by
    have heR : Real.exp R ≤ H := (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hxy))
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos R) heR
  have hR' := (div_le_iff₀ hmargin).mp hR
  rw [Real.rpow_def_of_pos hHp, Real.rpow_def_of_pos hq]
  apply Real.exp_monotone
  nlinarith only [hR', mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ ν)]

/-- Sharp LeVeque–Roth over ℚ(√2), using the relative multiplicative height
of the represented point. No coprimality hypothesis is needed on the input. -/
theorem omega_quadratic_leveque_roth :
    ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℝ, ∀ x y : IntSqrtTwo, y ≠ 0 →
      H₀ ≤ relativeHeight x y →
      (relativeHeight x y) ^ (-(2 + ε)) <
        |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) - quotientValue x y| := by
  intro ε hε
  obtain ⟨H₀, h⟩ := omega_quadratic_coordinate_height ε hε
  refine ⟨H₀, fun x y hy hh => ?_⟩
  obtain ⟨a, b, hb, _, hval, hheight⟩ := exists_coprime_pair x y hy
  rw [hheight, hval]
  exact h a b hb (hheight ▸ hh)

/-- The same field-height statement in written integral coordinates. -/
theorem omega_quadratic_leveque_roth_triple :
    ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℝ, ∀ (a b : ℤ) (q : ℕ), 0 < q →
      H₀ ≤ tripleHeight a b q →
      (tripleHeight a b q) ^ (-(2 + ε)) <
        |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) -
          ((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (q : ℝ)| := by
  intro ε hε
  obtain ⟨H₀, h⟩ := omega_quadratic_leveque_roth ε hε
  refine ⟨H₀, fun a b q hq hh => ?_⟩
  have hq' : (q : IntSqrtTwo) ≠ 0 := by exact_mod_cast hq.ne'
  have h' := h ⟨a, b⟩ (q : IntSqrtTwo) hq' hh
  rw [quotientValue, map_natCast, realEmbedding_apply] at h'
  exact h'

end LemniscateDyadic
