import LemniscateDyadic.Analytic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

noncomputable section

namespace LemniscateDyadic.GaussianProof

open QuadraticPi OAI.PiExponent SeparatedWeightPA
open LemniscateDeterminant LemniscateInterpolationMatrix
open LemniscateDataConstruction LemniscateExponentConditional
open LemniscateAnalytic LemniscateAnalyticRowData
open LemniscateTranslatedDeterminant LemniscateLogParameterChart
open LemniscateJetDeterminant LemniscateJetParameter LemniscateJetMultiplier
open LemniscateLogJetDeterminant LemniscateAnalyticJetRealization LemniscateClearedRowTaylor
open MvPowerSeries
open scoped BigOperators

abbrev modulus (z : GaussianInt) : ℝ := ‖(z : ℂ)‖

def weightProxy {m : ℕ} (q : Fin m → GaussianInt) (i : Fin m) : ℕ := ⌈modulus (q i)⌉₊

theorem weightProxy_two_le {m : ℕ} {q : Fin m → GaussianInt}
    (hq : ∀ i, 2 ≤ modulus (q i)) (i : Fin m) : 2 ≤ weightProxy q i := by
  exact_mod_cast (hq i).trans (Nat.le_ceil (modulus (q i)))

theorem log_le_weight {m : ℕ} (q : Fin m → GaussianInt) (i : Fin m)
    (hq : 2 ≤ modulus (q i)) :
    Real.log (modulus (q i)) ≤ MatrixArithmetic.logWeights (weightProxy q) i := by
  exact (Real.log_le_log (by linarith) (Nat.le_ceil _)).trans (Nat.le_ceil _)

theorem weight_lt_log_add_two {m : ℕ} (q : Fin m → GaussianInt) (i : Fin m)
    (hq : 2 ≤ modulus (q i)) :
    MatrixArithmetic.logWeights (weightProxy q) i < Real.log (modulus (q i)) + 2 := by
  have hx : 0 < modulus (q i) := by linarith
  have hQ : 0 < (weightProxy q i : ℝ) := hx.trans_le (Nat.le_ceil _)
  have hceil : (weightProxy q i : ℝ) < modulus (q i) + 1 :=
    Nat.ceil_lt_add_one hx.le
  have hr : (weightProxy q i : ℝ) / modulus (q i) < 2 :=
    (div_lt_iff₀ hx).2 (by linarith)
  have hl := Real.log_le_sub_one_of_pos (div_pos hQ hx)
  rw [Real.log_div hQ.ne' hx.ne'] at hl
  have hw := Nat.ceil_lt_add_one (Real.log_natCast_nonneg (weightProxy q i))
  change (⌈Real.log (weightProxy q i : ℝ)⌉₊ : ℝ) < _
  linarith

def center {m : ℕ} (N : ℕ) (p q : Fin m → GaussianInt) (j : Fin (N ^ 2))
    (i : Fin m) : ℂ := gaussianCenter N j * (p i : ℂ) / (q i : ℂ)

theorem center_distinct {m N : ℕ} (p q : Fin m → GaussianInt)
    (hp : ∀ i, p i ≠ 0) (hq : ∀ i, q i ≠ 0) :
    CoordinatewiseDistinct (center N p q) := by
  intro i j k h
  apply gaussianCenter_injective N
  have h' : gaussianCenter N j * (p i : ℂ) = gaussianCenter N k * (p i : ℂ) := by
    simpa only [center, div_left_inj' (GaussianInt.toComplex_eq_zero.not.mpr (hq i))] using h
  exact mul_right_cancel₀ (GaussianInt.toComplex_eq_zero.not.mpr (hp i)) h'

def displacement {m N : ℕ} (p q : Fin m → GaussianInt) (j : Fin (N ^ 2))
    (i : Fin m) : ℂ :=
  gaussianCenter N j * ((p i : ℂ) / (q i : ℂ) - (Lemniscate.Omega : ℂ))

theorem displacement_bound {m N : ℕ} (p q : Fin m → GaussianInt)
    (ν : ℝ) (hν : 0 ≤ ν) (hN : 1 ≤ N)
    (hq : ∀ i, 2 ≤ modulus (q i))
    (herr : ∀ i, ‖(Lemniscate.Omega : ℂ) - (p i : ℂ) / (q i : ℂ)‖ ≤ modulus (q i) ^ (-ν))
    (j : Fin (N ^ 2)) (i : Fin m) :
    ‖displacement p q j i‖ ≤ Real.exp
      ((Real.log (Real.sqrt 2 * N) + 2 * ν) - ν * MatrixArithmetic.logWeights (weightProxy q) i) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < Real.sqrt 2 * (N : ℝ) := by positivity
  have hqpos : 0 < modulus (q i) := by have := hq i; linarith
  rw [displacement, norm_mul, norm_sub_rev]
  calc
    _ ≤ (Real.sqrt 2 * N) * modulus (q i) ^ (-ν) :=
      mul_le_mul (LemniscateGrid.norm_point_le_sqrt_two_mul (gridEquiv N j))
        (herr i) (norm_nonneg _) hlog.le
    _ = Real.exp (Real.log (Real.sqrt 2 * N) - ν * Real.log (modulus (q i))) := by
      rw [Real.rpow_def_of_pos hqpos, sub_eq_add_neg, Real.exp_add, Real.exp_log hlog]
      congr 2
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hw := mul_le_mul_of_nonneg_left (weight_lt_log_add_two q i (hq i)).le hν
      linarith

private def columnMonomial {m : ℕ} {w0 H : ℝ} {w : Fin m → ℝ} (u : LemniscateDeterminant.Column w0 w H) :
    LemniscateInterpolation.EllipticPolynomial m :=
  MvPolynomial.monomial (InterpolationMatrix.exponentVector u.val.val) 1

def jetMatrix {m : ℕ} (N S : ℕ) (w0 v0 θ F H : ℝ) (Q : Fin m → ℕ)
    (c : Fin (N ^ 2) → Fin m → ℂ) :
    Matrix (LemniscateDeterminant.Row N v0 θ (MatrixArithmetic.logWeights Q) H)
      (LemniscateDeterminant.Column w0 (MatrixArithmetic.logWeights Q) H) ℂ :=
  fun r u => coeff (InterpolationMatrix.exponentVector r.2.val)
    (truncatedJet S (c r.1) (localLogOrders Q F v0) (columnMonomial u))

abbrev minor {ν cost : ℝ} (d : ScalarData ν cost) (p q : Fin d.B.m → GaussianInt)
    (S : ℕ) (H : ℝ) (selection : Row d (weightProxy q) H → Column d (weightProxy q) H) :
    Matrix (Row d (weightProxy q) H) (Row d (weightProxy q) H) ℂ :=
  (jetMatrix d.N S d.B.w0 d.B.v0 d.B.theta (1 / (d.B.theta : ℝ)) H (weightProxy q)
    (center d.N p q)).submatrix id selection

theorem cofinal_minors (B : BaseData) (N : ℕ) (hK : B.K = N ^ 2) :
    ∃ T : Thresholds B.m, ∀ (p q : Fin B.m → GaussianInt),
      (∀ i, p i ≠ 0) → (∀ i, 2 ≤ modulus (q i)) →
      AboveThresholds T (rationalLogWeights (weightProxy q)) →
      ∀ F : ℝ, 1 / (B.theta : ℝ) ≤ F →
        ∀ L : ℕ, ∃ H : ℕ, L ≤ H ∧ 0 < H ∧
          ∃ S : ℕ, (H : ℚ) ≤ (S : ℚ) * B.v0 ∧
            ∃ sel : LemniscateDeterminant.Row N B.v0 B.theta (MatrixArithmetic.logWeights (weightProxy q)) H →
                LemniscateDeterminant.Column B.w0 (MatrixArithmetic.logWeights (weightProxy q)) H,
              Function.Injective sel ∧
              ((jetMatrix N S B.w0 B.v0 B.theta F H (weightProxy q) (center N p q)).submatrix id sel).det ≠ 0 := by
  classical
  obtain ⟨T, hT⟩ := LemniscateGlobalInterpolation.ellipticSeparatedWeightPA B
  refine ⟨T, ?_⟩
  intro p q hp hq hthreshold F hF L
  let Q := weightProxy q
  have hQ := weightProxy_two_le hq
  let w := rationalLogWeights Q
  have hw : ∀ i, 0 < w i := by
    intro i
    have h := MatrixArithmetic.ceil_log_weight_pos (hQ i)
    change 0 < MatrixArithmetic.logWeights Q i at h
    rw [← rationalLogWeights_cast] at h
    exact_mod_cast h
  let v := jetWeights B w
  have hv := jetWeights_pos B w hw
  have hvw (i : Fin (B.m + 1)) :
      (v i : ℝ) = InterpolationMatrix.rowWeights B.v0 B.theta (MatrixArithmetic.logWeights Q) i := by
    simpa only [w, rationalLogWeights_cast] using jetWeights_eq_rowWeights B w i
  have hq0 (i : Fin B.m) : q i ≠ 0 := by
    intro hz
    have h := hq i
    norm_num [modulus, hz, GaussianInt.toComplex_zero] at h
  let c := center N p q
  let C (j : Fin B.K) := c (Fin.cast hK j)
  have hC : CoordinatewiseDistinct C := by
    intro i j k h
    exact (finCongr hK).injective (center_distinct p q hp hq0 i h)
  obtain ⟨D, hD, hc⟩ := hT w hthreshold
  obtain ⟨H₀, hH₀⟩ := hc C hC
  obtain ⟨H, hLH, hHH, hdiv⟩ := exists_large_multiple D H₀ (max L 1) hD
  let S : ℕ := ⌈(H : ℚ) / B.v0⌉₊
  have hS : (H : ℚ) ≤ (S : ℚ) * B.v0 :=
    (div_le_iff₀ B.v0_pos).mp (Nat.le_ceil _)
  let orders := localLogOrders Q F (B.v0 : ℝ)
  have horders (i : Fin B.m) : v i.succ ≤ (orders i : ℚ) * v 0 := by
    simpa [v, SeparatedWeightPA.jetWeights, w, orders] using
      localLogOrders_weight_bound B Q hQ F hF i
  let P (a : LemniscateInterpolation.WeightedPolynomials B w H) := a.val
  have hpack : Function.Surjective (fun a (j : Fin (N ^ 2)) =>
      JetGeometry.rationalCoefficientPacket v (H : ℚ) (LemniscateInterpolation.formalJet (c j) (P a))) := by
    intro y
    obtain ⟨a, ha⟩ := hH₀ H hHH hdiv (fun j => y (Fin.cast hK j))
    refine ⟨a, ?_⟩
    funext j
    simpa [LemniscateInterpolation.packetMap, C, P] using congrFun ha (Fin.cast hK.symm j)
  have ht := (formal_packets_surjective_iff_truncated v (fun i => (hv i).le)
    (H : ℚ) S (by simpa [v, SeparatedWeightPA.jetWeights] using hS)
    orders horders c P).mp hpack
  let E := rowIndexEquiv N v hv (H : ℚ) B.v0 B.theta (MatrixArithmetic.logWeights Q) hvw
  have hcast : ((H : ℚ) : ℝ) = (H : ℝ) := by norm_cast
  let e := E.trans (Equiv.cast (congrArg
    (LemniscateDeterminant.Row N B.v0 B.theta (MatrixArithmetic.logWeights Q)) hcast))
  have hsurj : Function.Surjective (jetMatrix N S B.w0 B.v0 B.theta F H Q c).mulVecLin := by
    intro y
    obtain ⟨a, ha⟩ := ht (fun j b => y (e (j, b)))
    refine ⟨fun u => (P a).coeff (InterpolationMatrix.exponentVector u.val.val), ?_⟩
    funext r
    have hr := congrFun (congrFun ha (e.symm r).1) (e.symm r).2
    have hrow (b : Fin (N ^ 2) × LemniscateJetDeterminant.JetIndex v (H : ℚ)) :
        (e b).1 = b.1 ∧ (e b).2.val = fun i => b.2.val i := by
      have he : (e b).1 = (E b).1 ∧ (e b).2.val = (E b).2.val := by
        generalize hcast = hh
        cases hh
        exact ⟨rfl, rfl⟩
      exact he
    have hb := hrow (e.symm r)
    rw [e.apply_symm_apply] at hr hb
    change coeff (e.symm r).2.val (truncatedJet S (c (e.symm r).1) orders (P a)) = _ at hr
    rw [← hb.1, ← FormalMatrixBridge.exponentVector_coe (e.symm r).2.val, ← hb.2] at hr
    rw [← hr]
    have hpoly := LemniscateWeightedBasis.sum_monomial_coeff_eq (B.w0 : ℝ) (H : ℝ)
      (MatrixArithmetic.logWeights Q) (by exact_mod_cast B.w0_pos)
      (fun i => MatrixArithmetic.ceil_log_weight_pos (hQ i)) (P a)
      (fun f hf => (a.property f hf).1) (by
        simpa only [w, rationalLogWeights_cast, Rat.cast_natCast] using
          LemniscateWeightedBasis.weightedPolynomials_real_degree B w H a)
    change (∑ u, jetMatrix N S B.w0 B.v0 B.theta F H Q c r u *
      (P a).coeff (InterpolationMatrix.exponentVector u.val.val)) = _
    conv_rhs => rw [← hpoly, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [show MvPolynomial.monomial (InterpolationMatrix.exponentVector u.val.val)
        ((P a).coeff (InterpolationMatrix.exponentVector u.val.val)) =
      (P a).coeff (InterpolationMatrix.exponentVector u.val.val) • columnMonomial u by
        simp [columnMonomial, MvPolynomial.smul_monomial]]
    simp only [map_smul, smul_eq_mul, jetMatrix]
    exact mul_comm _ _
  obtain ⟨sel, hsel, hdet⟩ := InterpolationMatrix.exists_full_row_minor_of_surjective _ hsurj
  exact ⟨H, (le_max_left _ _).trans hLH, by omega, S, hS, sel, hsel, hdet⟩

open LemniscateSameMinorBound in
def displacedMinor {ν : ℝ} (d : ScalarData ν fixedCost) (p q : Fin d.B.m → GaussianInt)
    (H : ℝ) (sel : Row d (weightProxy q) H → Column d (weightProxy q) H) :
    Matrix (Row d (weightProxy q) H) (Row d (weightProxy q) H) ℂ :=
  displacedMatrix basePoint (Nat.ceil (H / (d.B.w0 : ℝ)))
    (fun r => basePoint + (Lemniscate.Omega : ℂ) * gaussianCenter d.N r.1)
    (rowOrder d (weightProxy q) H) (rowBeta d (weightProxy q) H)
    (fun r => displacement p q r.1) (fun u => xDegree (sel u)) (fun u => yDegree (sel u))
    (fun u => additiveDegree (sel u))

open LemniscateSameMinorBound in
/-- Entrywise chart identity with the original EPA centers and selected monomials. -/
theorem displacedMinor_entry {ν : ℝ} (d : ScalarData ν fixedCost)
    (p q : Fin d.B.m → GaussianInt) (hq : ∀ i, 2 ≤ modulus (q i)) (H : ℝ)
    (sel : Row d (weightProxy q) H → Column d (weightProxy q) H)
    (r u : Row d (weightProxy q) H) :
    displacedMinor d p q H sel r u = coeff (InterpolationMatrix.exponentVector r.2.val)
      (((multiplierSeries ((Lemniscate.Omega : ℂ) * gaussianCenter d.N r.1)).toMvPowerSeries
          (0 : Fin (d.B.m + 1))) ^ Nat.ceil (H / (d.B.w0 : ℝ)) *
        parameterMap ySeries ySeries_constant
          (LemniscateInterpolation.formalJet (center d.N p q r.1) (columnMonomial (sel u)))) := by
  let l : ℂ := (Lemniscate.Omega : ℂ) * gaussianCenter d.N r.1
  let beta := rowBeta d (weightProxy q) H r
  have hexp : InterpolationMatrix.exponentVector r.2.val =
      Finsupp.cons (rowOrder d (weightProxy q) H r) beta := by
    ext i
    cases i using Fin.cases <;>
      simp [rowOrder, beta, rowBeta, InterpolationMatrix.exponentVector_apply]
  have hdelta : displacement p q r.1 = fun i => center d.N p q r.1 i - l := by
    funext i
    unfold displacement center l
    ring
  rw [hexp]
  unfold columnMonomial
  rw [← map_pow, coeff_lift_mul_parameter_formalJet LemniscateOmegaNormalization.omegaPair_g₂_eq_four]
  unfold displacedMinor displacedMatrix
  dsimp only
  rw [hdelta]
  exact displaced_rowTest_eq_coeff l (grid_shift_mem_lattice d.N r.1)
    (Nat.ceil (H / (d.B.w0 : ℝ))) (xDegree (sel u)) (yDegree (sel u))
    (rowOrder d (weightProxy q) H r)
    (source_pole_le d (weightProxy q) H (weightProxy_two_le hq) (sel u))
    (center d.N p q r.1) (additiveDegree (sel u)) beta

open LemniscateSameMinorBound in
private theorem norm_transport_rat {ν : ℝ} (d : ScalarData ν fixedCost)
    (p q : Fin d.B.m → GaussianInt) (hq : ∀ i, 2 ≤ modulus (q i)) (H : ℚ) (S : ℕ) {H' : ℝ} (hH : (H : ℝ) = H')
    (hS : H ≤ (S : ℚ) * rationalJetWeights d (weightProxy q) 0)
    (sel : Row d (weightProxy q) H' → Column d (weightProxy q) H') :
    ‖(minor d p q S H' sel).det‖ ≤
      omegaInverseConstant ^ (Nat.ceil (H' / (d.B.w0 : ℝ)) *
        Fintype.card (Row d (weightProxy q) H')) *
      ‖(displacedMinor d p q H' sel).det‖ := by
  subst H'
  classical
  let Q := weightProxy q
  let v := rationalJetWeights d Q
  have hv := rationalJetWeights_pos d Q (weightProxy_two_le hq)
  let : Fintype (LemniscateJetDeterminant.JetIndex v H) :=
    Fintype.ofEquiv _ (FormalMatrixBridge.rationalJetIndexEquiv v hv H).symm
  let e := rowIndexEquiv d.N v hv H d.B.v0 d.B.theta (MatrixArithmetic.logWeights Q)
    (rationalJetWeights_cast d Q)
  let P := fun u : Column d Q (H : ℝ) => columnMonomial u
  let c := center d.N p q
  let f := fun a j => LemniscateInterpolation.formalJet (c j) (P a)
  let g (j : Fin (d.N ^ 2)) := (multiplierSeries ((Lemniscate.Omega : ℂ) *
    gaussianCenter d.N j)).toMvPowerSeries (0 : Fin (d.B.m + 1))
  let D := Nat.ceil ((H : ℝ) / (d.B.w0 : ℝ))
  let T := localLogOrders Q (1 / (d.B.theta : ℝ)) d.B.v0
  have hT := rationalJetWeights_logOrder_le d Q (weightProxy_two_le hq)
  have hlinear (_j : Fin (d.N ^ 2)) : ‖PowerSeries.coeff 1 ySeries‖ = 1 := by
    rw [ySeries_linear LemniscateOmegaNormalization.omegaPair_g₂_eq_four]
    simp
  have hmul := congrArg norm (det_selected_centerPacketMatrix_mul_pow v (fun i => (hv i).le) H
    g D (fun a j => parameterMap ySeries ySeries_constant (f a j)) (fun b => sel (e b)))
  rw [norm_mul, norm_prod] at hmul
  simp only [norm_pow] at hmul
  rw [norm_det_selected_centerPacketMatrix_parameter v (fun i => (hv i).le) H
    (fun _ => ySeries) (fun _ => ySeries_constant) hlinear f (fun b => sel (e b)),
    det_selected_fullLog_eq_truncatedJet v (fun i => (hv i).le) H S hS T hT c P] at hmul
  have htrunc :
      (centerPacketMatrix v H (fun a j => truncatedJet S (c j) T (P a))).submatrix id
          (fun b => sel (e b)) = (minor d p q S (H : ℝ) sel).submatrix e e := by
    ext b a
    change coeff b.2.val _ = coeff (InterpolationMatrix.exponentVector (fun i => b.2.val i)) _
    rw [FormalMatrixBridge.exponentVector_coe]
    rfl
  have htrans :
      (centerPacketMatrix v H (fun a j =>
        g j ^ D * parameterMap ySeries ySeries_constant (f a j))).submatrix id
          (fun b => sel (e b)) = (displacedMinor d p q (H : ℝ) sel).submatrix e e := by
    ext b a
    simp only [Matrix.submatrix_apply, id_eq, centerPacketMatrix]
    change coeff b.2.val _ = displacedMinor d p q (H : ℝ) sel (e b) (e a)
    rw [displacedMinor_entry d p q hq, show (e b).1 = b.1 from rfl,
      show (e b).2.val = (fun i => b.2.val i) from rfl, FormalMatrixBridge.exponentVector_coe]
  rw [htrunc, htrans, Matrix.det_submatrix_equiv_self, Matrix.det_submatrix_equiv_self] at hmul
  let κ := ↥(strictWeightedSimplex (InterpolationMatrix.rowWeights
    (d.B.v0 : ℝ) (d.B.theta : ℝ) (MatrixArithmetic.logWeights Q)) (H : ℝ))
  have hcard : Fintype.card (LemniscateJetDeterminant.JetIndex v H) = Fintype.card κ :=
    Fintype.card_congr (realJetIndexEquiv v hv H _ (rationalJetWeights_cast d Q))
  rw [hcard] at hmul
  let s (j : Fin (d.N ^ 2)) :=
    omegaMultiplier (basePoint + (Lemniscate.Omega : ℂ) * gaussianCenter d.N j)
  have hs (j : Fin (d.N ^ 2)) : s j ≠ 0 ∧
      ∀ n : ℕ, ‖(s j)⁻¹ ^ n‖ ≤ omegaInverseConstant ^ n :=
    omegaInverseConstant_bound d.N (gridEquiv d.N j)
  exact norm_le_of_packet_multiplier_identity (κ := κ) s D omegaInverseConstant
    (minor d p q S (H : ℝ) sel).det (displacedMinor d p q (H : ℝ) sel).det
    (fun j => (hs j).1) (zero_le_one.trans omegaInverseConstant_one_le)
    (fun j => (hs j).2 _) (by simpa only [g, LemniscateActualMinorTransport.multiplier_constant] using hmul)

open LemniscateSameMinorBound in
set_option maxHeartbeats 1000000 in
theorem norm_transport {ν : ℝ} (d : ScalarData ν fixedCost)
    (p q : Fin d.B.m → GaussianInt) (hq : ∀ i, 2 ≤ modulus (q i)) (H S : ℕ)
    (hS : (H : ℚ) ≤ (S : ℚ) * d.B.v0)
    (sel : Row d (weightProxy q) H → Column d (weightProxy q) H) :
    ‖(minor d p q S H sel).det‖ ≤
      omegaInverseConstant ^ (Nat.ceil ((H : ℝ) / (d.B.w0 : ℝ)) *
        Fintype.card (Row d (weightProxy q) (H : ℝ))) *
      ‖(displacedMinor d p q H sel).det‖ := by
  exact norm_transport_rat d p q hq (H : ℚ) S (Rat.cast_natCast H) hS sel

end LemniscateDyadic.GaussianProof
