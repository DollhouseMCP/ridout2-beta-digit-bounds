import LemniscateDyadic.SiegelLandauGrowth
import QuadraticPi.LemniscateActualMinorTransport

noncomputable section

namespace LemniscateDyadic.SiegelLandau

open QuadraticPi OAI OAI.PiExponent Filter
open LemniscateDataConstruction LemniscateExponentConditional LemniscatePeriod
open LemniscateAnalytic LemniscateSameMinorBound LemniscateAnalyticRowData
open LemniscateTranslatedDeterminant LemniscateDisplacement LemniscateAnalyticRemainder
open scoped BigOperators Topology

private def taggedCost (zT : ℂ) (D : ℕ) (H R wmin : ℝ) : ℝ :=
  ((D : ℝ) / H) * (Real.log growthBase +
    Real.pi * (R / Lemniscate.Omega + 1) ^ 2) +
      Real.log (2 * (R + ‖zT‖)) / wmin

private theorem taggedColumn_bound {m : ℕ}
    (zT : ℂ) (D a b : ℕ) (alpha : Fin m → ℕ) (A : Fin m →₀ ℕ)
    (hdegree : 2 * a + 3 * b ≤ D)
    {R H wmin : ℝ} (hR : 1 ≤ R) (hH : 0 < H) (hmin : 0 < wmin)
    (halpha : ((∑ i, alpha i : ℕ) : ℝ) ≤ H / wmin)
    {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖omegaTagColumn zT D a b alpha A z‖ ≤
      Real.exp (H * taggedCost zT D H R wmin) := by
  have hg := omegaTagColumn_growth_of_monomial_bound growthBase_one_le monomial_growth
    zT D a b alpha A hdegree hR hmin halpha hz
  convert hg using 1
  congr 1
  unfold taggedCost
  field_simp

private theorem taggedDeterminant_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m N : ℕ} (hN : 1 ≤ N) (zT : ℂ) (D : ℕ)
    (tags : Finset (Fin m →₀ ℕ)) (group : ι → ↥tags)
    (grid : ι → LemniscateGrid.Index N) (ell : ι → ℕ)
    (a b : ι → ℕ) (alpha : ι → Fin m → ℕ)
    {H v0 wmin : ℝ} (hH : 0 < H) (hmin : 0 < wmin)
    (hdegree : ∀ c, 2 * a c + 3 * b c ≤ D)
    (halpha : ∀ c, ((∑ i, alpha c i : ℕ) : ℝ) ≤ H / wmin)
    (hell : ((∑ r, ell r : ℕ) : ℝ) ≤ (Fintype.card ι : ℝ) * H / v0) :
    ‖Matrix.det (fun r c => AnalyticCollision.rowTest (ell r)
        (fun u => omegaTagColumn zT D (a c) (b c) (alpha c) (group r).val
          (zT + (Lemniscate.Omega : ℂ) * LemniscateGrid.point (grid r) +
            Complex.log (1 + u))))‖ ≤
      Real.exp (-(Real.log 2 / 4) *
        (∑ A : ↥tags, (Collision.multiplicity Finset.univ group A : ℝ) ^ 2) +
          (Fintype.card ι : ℝ) * H *
            (taggedCost zT D H
                (omegaGridRadiusCoefficient zT * (N : ℝ)) wmin +
              Real.log 2 / v0 + Collision.collisionRemainder (Fintype.card ι) H)) := by
  classical
  let R : ℝ := omegaGridRadiusCoefficient zT * (N : ℝ)
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hr := omegaGridRadiusCoefficient_one_le zT
  have hR : 1 ≤ R := by dsimp [R]; nlinarith
  let Rnn : NNReal := NNReal.mk R (zero_le_one.trans hR)
  have hRnn : 0 < Rnn := by change 0 < R; linarith
  let f : ↥tags → ι → ℂ → ℂ := fun A c =>
    omegaTagColumn zT D (a c) (b c) (alpha c) A.val
  let center : ι → ℂ := fun r =>
    zT + (Lemniscate.Omega : ℂ) * LemniscateGrid.point (grid r)
  have hg := AnalyticCollision.translated_row_determinant_exp_bound
    group f center ell Rnn hRnn hH
    (fun A c => omegaTagColumn_entire zT D (a c) (b c) (alpha c) A.val)
    (fun A c z hz => taggedColumn_bound zT D (a c) (b c)
      (alpha c) A.val (hdegree c) hR hH hmin (halpha c)
        (by
          have he : ‖z‖ = R := by
            simpa only [Metric.mem_sphere, dist_zero_right, Rnn, NNReal.coe_mk] using hz
          rw [he]))
    (fun r => omegaGrid_center_radius zT hN (grid r)) hell
  exact hg

private theorem translated_term_explicit {ι : Type*} [Fintype ι] [DecidableEq ι] {m N : ℕ}
    (hN : 1 ≤ N) (zT : ℂ) (D : ℕ) (grid : ι → LemniscateGrid.Index N)
    (ell : ι → ℕ) (a b : ι → ℕ) (alpha : ι → Fin m → ℕ)
    (w : Fin m → ℝ) (H C nu wmin v0 Acut eta bbar : ℝ)
    (beta : ι → Fin m →₀ ℕ) (delta : ι → Fin m → ℂ) (group : ι → Tag w H)
    (hH : 0 < H) (hC : 0 ≤ C) (hnu : 0 ≤ nu) (hmin : 0 < wmin)
    (hw : ∀ i, wmin ≤ w i) (hA : 0 ≤ Acut) (heta : 0 ≤ eta)
    (hdegree : ∀ c, 2*a c+3*b c ≤ D)
    (halpha : ∀ c, ∑ i, w i * (alpha c i : ℝ) ≤ H)
    (hell : ((∑ r, ell r : ℕ) : ℝ) ≤ (Fintype.card ι : ℝ)*H/v0)
    (hdelta : ∀ r i, ‖delta r i‖ ≤ Real.exp (C-nu*w i))
    (hmean : ∑ r, indexWeight w (beta r) = (Fintype.card ι : ℝ)*H*bbar) :
    ‖(∏ r, rowScalar (beta r) (group r).val (delta r)) *
      (taggedMatrix zT D (fun r => zT+(Lemniscate.Omega : ℂ)*LemniscateGrid.point (grid r))
        ell a b alpha group).det‖ ≤
      Real.exp ((Fintype.card ι : ℝ)*H *
        ((Real.log 2+C)/wmin + taggedCost zT D H
          (omegaGridRadiusCoefficient zT*(N : ℝ)) wmin +
          Real.log 2/v0 + Collision.collisionRemainder (Fintype.card ι) H +
          max (-(Real.log 2/4)*eta^2*(Fintype.card ι : ℝ)/
            (H*(realWeightedSimplex w (Acut*H)).card))
            (-nu*(Acut*(1-eta)-bbar)))) := by
  classical
  by_cases hn : (∏ r, rowScalar (beta r) (group r).val (delta r)) = 0
  · rw [hn, zero_mul, norm_zero]
    exact (Real.exp_pos _).le
  have hwp (i) : 0 < w i := hmin.trans_le (hw i)
  have hc : 0 ≤ Real.log 2/4 := by positivity
  have hlow : 0 < ((realWeightedSimplex w (Acut*H)).card : ℝ) := by
    exact_mod_cast low_tag_count_pos w H Acut hwp hH.le hA
  have hb := beta_weight_le_of_scalar_product_ne_zero w H bbar beta delta group
    (fun i => (hwp i).le) hmean hn
  have hs := scalar_product_bound w H C nu wmin bbar beta delta group
    hC hnu hmin hw hdelta hmean
  have hd := taggedDeterminant_bound hN zT D
    (MatrixTranslation.transverseIndices w H) group grid ell a b alpha hH hmin hdegree
    (fun c => MatrixTranslationBounds.sum_exponents_le w (alpha c) H wmin
      hmin hw (halpha c)) hell
  have he := DeterminantAnalyticBound.translated_summand_bound group
    (fun A => indexWeight w A.val)
    (∏ r, rowScalar (beta r) (group r).val (delta r))
    (taggedMatrix zT D (fun r => zT+(Lemniscate.Omega : ℂ)*LemniscateGrid.point (grid r))
      ell a b alpha group).det hH hA heta hnu hc hlow
    (fun A => indexWeight_nonneg w (fun i => (hwp i).le) A.val) hb
    (low_tag_capacity w H Acut hwp) hs
    (show ‖(taggedMatrix zT D (fun r => zT+(Lemniscate.Omega : ℂ)*
      LemniscateGrid.point (grid r)) ell a b alpha group).det‖ ≤ _ from hd)
  convert he using 1
  ring_nf

/-- Full normalized upper bound for the actual displaced analytic row matrix.
Only its explicit row data, source degrees, displacement estimates and a
nonzero determinant are premises; the determinant bound is derived. -/
private theorem displaced_determinant_explicit {ι : Type*} [Fintype ι] [DecidableEq ι] {m N : ℕ}
    (hrows : 0 < Fintype.card ι) (hN : 1 ≤ N) (zT : ℂ) (D : ℕ)
    (grid : ι → LemniscateGrid.Index N) (ell : ι → ℕ)
    (a b : ι → ℕ) (alpha : ι → Fin m → ℕ)
    (w : Fin m → ℝ) (H C nu wmin v0 Acut eta bbar : ℝ)
    (beta : ι → Fin m →₀ ℕ) (delta : ι → Fin m → ℂ)
    (hH : 0 < H) (hC : 0 ≤ C) (hnu : 0 ≤ nu) (hmin : 0 < wmin)
    (hw : ∀ i, wmin ≤ w i) (hA : 0 ≤ Acut) (heta : 0 ≤ eta)
    (hdegree : ∀ c, 2*a c+3*b c ≤ D)
    (halpha : ∀ c, ∑ i, w i * (alpha c i : ℝ) ≤ H)
    (hell : ((∑ r, ell r : ℕ) : ℝ) ≤ (Fintype.card ι : ℝ)*H/v0)
    (hdelta : ∀ r i, ‖delta r i‖ ≤ Real.exp (C-nu*w i))
    (hmean : ∑ r, indexWeight w (beta r) = (Fintype.card ι : ℝ)*H*bbar)
    (hne : (displacedMatrix zT D
      (fun r => zT+(Lemniscate.Omega : ℂ)*LemniscateGrid.point (grid r))
      ell beta delta a b alpha).det ≠ 0) :
    Real.log ‖(displacedMatrix zT D
      (fun r => zT+(Lemniscate.Omega : ℂ)*LemniscateGrid.point (grid r))
      ell beta delta a b alpha).det‖ / ((Fintype.card ι : ℝ)*H) ≤
      (Real.log 2+C)/wmin + taggedCost zT D H
        (omegaGridRadiusCoefficient zT*(N : ℝ)) wmin +
        Real.log 2/v0 + Collision.collisionRemainder (Fintype.card ι) H +
        max (-(Real.log 2/4)*eta^2*(Fintype.card ι : ℝ)/
          (H*(realWeightedSimplex w (Acut*H)).card))
          (-nu*(Acut*(1-eta)-bbar)) +
        Real.log ((MatrixTranslation.transverseIndices w H).card : ℝ)/H := by
  classical
  have hwp (i) : 0 < w i := hmin.trans_le (hw i)
  have hcardpos : 0 < (MatrixTranslation.transverseIndices w H).card := by
    apply Finset.card_pos.mpr
    refine ⟨0, (MatrixTranslation.mem_transverseIndices w H hwp 0).mpr ?_⟩
    simpa using hH.le
  have hQ : 0 < ((MatrixTranslation.transverseIndices w H).card : ℝ) := by
    exact_mod_cast hcardpos
  have hex := det_displacedMatrix_expansion zT D
    (fun r => zT+(Lemniscate.Omega : ℂ)*LemniscateGrid.point (grid r))
    ell beta delta a b alpha w H hwp halpha
  refine DeterminantAnalyticBound.log_norm_sum_le
    (fun group : ι → Tag w H => (∏ r, rowScalar (beta r) (group r).val (delta r)) *
      (taggedMatrix zT D
        (fun r => zT+(Lemniscate.Omega : ℂ)*LemniscateGrid.point (grid r))
        ell a b alpha group).det) _ hrows hH hQ ?_ hex hne ?_
  · simp only [Fintype.card_fun, Tag, Fintype.card_coe, Nat.cast_pow, le_refl]
  · intro group
    exact translated_term_explicit hN zT D grid ell a b alpha w H C nu wmin v0
      Acut eta bbar beta delta group hH hC hnu hmin hw hA heta hdegree halpha
      hell hdelta hmean

open LemniscateJetCoordinateTransport LemniscateLogParameterChart
open LemniscateClearedRowTaylor LemniscateAnalyticJetRealization

private def clearedMatrix {nu cost : ℝ} (d : ScalarData nu cost)
    (p : Fin d.B.m → ℤ) (q : Fin d.B.m → ℕ) (H : ℝ)
    (selection : Row d q H → Column d q H) : Matrix (Row d q H) (Row d q H) ℂ :=
  displacedMatrix basePoint (Nat.ceil (H/(d.B.w0 : ℝ)))
    (fun r => basePoint+(Lemniscate.Omega : ℂ)*LemniscateGrid.point (rowGrid d q H r))
    (rowOrder d q H) (rowBeta d q H)
    (fun r => gridDelta p q (rowGrid d q H r) Lemniscate.Omega)
    (fun c => LemniscateDeterminant.xDegree (selection c))
    (fun c => LemniscateDeterminant.yDegree (selection c))
    (fun c => LemniscateDeterminant.additiveDegree (selection c))

section

variable {nu cost : ℝ} (d : ScalarData nu cost)
variable (p : Fin d.B.m → ℤ) (q : Fin d.B.m → ℕ)

/-- The same actual matrix after the parameter and common-multiplier maps. -/
private theorem clearedMatrix_eq_transformed (H : ℝ) (hq : ∀ i, 2 ≤ q i)
    (selection : Row d q H → Column d q H) :
    clearedMatrix d p q H selection =
      (transformedFullLogMatrix d.N d.B.w0 d.B.v0 d.B.theta H p q
        (fun _ => ySeries) (fun _ => ySeries_constant)
        (fun j => (multiplierSeries ((Lemniscate.Omega : ℂ)*
          LemniscateDeterminant.gaussianCenter d.N j)).toMvPowerSeries 0)
        (Nat.ceil (H/(d.B.w0 : ℝ)))).submatrix id selection := by
  classical
  ext r c
  let l : ℂ := (Lemniscate.Omega : ℂ)*LemniscateDeterminant.gaussianCenter d.N r.1
  let beta : Fin d.B.m →₀ ℕ := rowBeta d q H r
  have hexp : InterpolationMatrix.exponentVector r.2.val =
      Finsupp.cons (rowOrder d q H r) beta := by
    ext i
    cases i using Fin.cases <;>
      simp [rowOrder, beta, rowBeta, InterpolationMatrix.exponentVector_apply]
  have hdelta : gridDelta p q (rowGrid d q H r) Lemniscate.Omega =
      fun i => LemniscateDeterminant.centers d.N p q r.1 i-l := by
    funext i
    simp only [gridDelta, rowGrid, LemniscateGrid.rationalCenter,
      LemniscateDeterminant.centers, LemniscateArithmetic.center,
      LemniscateDeterminant.gaussianCenter, l]
    ring
  simp only [Matrix.submatrix_apply, id_eq, transformedFullLogMatrix, hexp]
  rw [← map_pow, coeff_lift_mul_parameter_formalJet
    LemniscateOmegaNormalization.omegaPair_g₂_eq_four]
  unfold clearedMatrix displacedMatrix
  dsimp only
  rw [hdelta]
  exact displaced_rowTest_eq_coeff l (grid_shift_mem_lattice d.N r.1)
    (Nat.ceil (H/(d.B.w0 : ℝ))) (LemniscateDeterminant.xDegree (selection c))
    (LemniscateDeterminant.yDegree (selection c)) (rowOrder d q H r)
    (source_pole_le d q H hq (selection c))
    (LemniscateDeterminant.centers d.N p q r.1)
    (LemniscateDeterminant.additiveDegree (selection c)) beta

private theorem matrix_multiplier_constant (l : ℂ) :
    MvPowerSeries.constantCoeff ((multiplierSeries l).toMvPowerSeries
      (0 : Fin (d.B.m+1))) = omegaMultiplier (basePoint+l) := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← FormalLogTruncation.liftSeries_eq_toMvPowerSeries, FormalLogJet.coeff_liftSeries]
  rw [ite_eq_left (by ext i; rfl)]
  simp [
    multiplierSeries,
    basePoint, logParameter_zero]

/-- Exact determinant-norm equality, including every clearing factor. -/
private theorem norm_clearedMatrix_eq (J S : ℕ) (hq : ∀ i, 2 ≤ q i)
    (hS : (J : ℝ) ≤ (S : ℝ)*(d.B.v0 : ℝ))
    (selection : Row d q (J : ℝ) → Column d q (J : ℝ)) :
    ‖(clearedMatrix d p q (J : ℝ) selection).det‖ =
      (∏ j : Fin (d.N^2), ‖omegaMultiplier (basePoint+(Lemniscate.Omega : ℂ)*
        LemniscateDeterminant.gaussianCenter d.N j)‖ ^
          (Nat.ceil ((J : ℝ)/(d.B.w0 : ℝ)) * Fintype.card
            ↥(strictWeightedSimplex (InterpolationMatrix.rowWeights
              (d.B.v0 : ℝ) (d.B.theta : ℝ) (MatrixArithmetic.logWeights q)) (J : ℝ)))) *
      ‖(minor d p q S (J : ℝ) selection).det‖ := by
  rw [clearedMatrix_eq_transformed d p q _ hq selection]
  have h := norm_det_transformed_eq_selectedMinor d.N S d.B.w0 d.B.v0 d.B.theta
    (1/(d.B.theta : ℝ)) (J : ℚ) (rationalJetWeights d q)
    (rationalJetWeights_pos d q hq) p q (rationalJetWeights_cast d q)
    (rationalJetWeights_base_bound d q S J hS)
    (rationalJetWeights_logOrder_le d q hq)
    (fun _ => ySeries) (fun _ => ySeries_constant)
    (fun _ => by rw [ySeries_linear LemniscateOmegaNormalization.omegaPair_g₂_eq_four]; simp)
    (fun j => (multiplierSeries ((Lemniscate.Omega : ℂ)*
      LemniscateDeterminant.gaussianCenter d.N j)).toMvPowerSeries 0)
    (Nat.ceil ((J : ℝ)/(d.B.w0 : ℝ))) selection
  simpa only [Rat.cast_natCast, matrix_multiplier_constant, minor] using! h

end


/-- Uniform cost with rational majorants for the analytic constants. -/
def boundedAnalyticCost {νEff : ℝ} (d : ScalarData νEff 1000) (ν X : ℝ) : ℝ :=
  1000 * (d.B.K : ℝ) / (d.B.w0 : ℝ) + Real.log 2 / (d.B.v0 : ℝ) +
    (ν + Real.log (256 * (d.B.K : ℝ))) / X

theorem analytic_bound {νEff : ℝ} (ν : ℝ) (hν : 0 ≤ ν)
    (d : ScalarData νEff 1000) (p : Fin d.B.m → ℤ) (q : Fin d.B.m → ℕ)
    (X : ℝ) (hq : ∀ i, 2 ≤ q i) (hX : 0 < X)
    (hw : ∀ i, X ≤ MatrixArithmetic.logWeights q i)
    (herr : ∀ i, |Lemniscate.Omega - (p i : ℝ)/q i| ≤ (q i : ℝ)^(-ν))
    (H : ℕ) (hH : 0 < H) (S : ℕ) (hS : (H : ℝ) ≤ (S : ℝ) * d.B.v0)
    (selection : Row d q H → Column d q H)
    (hdet : (minor d p q S H selection).det ≠ 0) :
    Real.log ‖(minor d p q S H selection).det‖ / (rowCount d q H * H) ≤
      boundedAnalyticCost d ν X + remainder d q H +
        max (-collisionRate d q H) (-ν*((d.P.A : ℝ)*(1-d.P.eta)-mean d q H)) := by
  classical
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hN := gridSide_one_le d
  have hNr : (1 : ℝ) ≤ d.N := by exact_mod_cast hN
  have hrows := row_card_pos d q H hq hHR
  have hiden := norm_clearedMatrix_eq d p q H S hq hS selection
  have hfactor : (1 : ℝ) ≤ ∏ j : Fin (d.N^2),
      ‖omegaMultiplier (basePoint + (Lemniscate.Omega : ℂ) *
        LemniscateDeterminant.gaussianCenter d.N j)‖ ^
      (Nat.ceil ((H : ℝ)/(d.B.w0 : ℝ)) * Fintype.card
        ↥(strictWeightedSimplex (InterpolationMatrix.rowWeights
          (d.B.v0 : ℝ) (d.B.theta : ℝ) (MatrixArithmetic.logWeights q)) (H : ℝ))) := by
    apply Finset.one_le_prod₀
    intro j _
    exact one_le_pow₀ (grid_multiplier_one_le d.N (LemniscateDeterminant.gridEquiv d.N j))
  have hnorm : ‖(minor d p q S H selection).det‖ ≤ ‖(clearedMatrix d p q H selection).det‖ := by
    rw [hiden]
    exact le_mul_of_one_le_left (norm_nonneg _) hfactor
  have hcleared : (clearedMatrix d p q H selection).det ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hnorm
    exact hdet (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _)))
  have hdelta : ∀ r i, ‖gridDelta p q (rowGrid d q H r) Lemniscate.Omega i‖ ≤
      Real.exp ((Real.log (Real.sqrt 2*d.N)+ν)-ν*MatrixArithmetic.logWeights q i) := by
    intro r
    apply gridDelta_exp_bound p q (rowGrid d q H r) Lemniscate.Omega ν hN hν
      (fun i => (by have := hq i; omega))
    intro i
    simpa only [abs_sub_comm] using herr i
  have ha := displaced_determinant_explicit hrows hN basePoint
    (Nat.ceil ((H : ℝ)/(d.B.w0 : ℝ))) (rowGrid d q H) (rowOrder d q H)
    (fun c => LemniscateDeterminant.xDegree (selection c))
    (fun c => LemniscateDeterminant.yDegree (selection c))
    (fun c => LemniscateDeterminant.additiveDegree (selection c))
    (MatrixArithmetic.logWeights q) H (Real.log (Real.sqrt 2*d.N)+ν) ν X
    d.B.v0 d.P.A d.P.eta (mean d q H) (rowBeta d q H)
    (fun r => gridDelta p q (rowGrid d q H r) Lemniscate.Omega)
    hHR (gridDelta_cost_nonneg ν hN hν) hν hX hw
    (by exact_mod_cast d.P.A_pos.le) d.P.eta_pos.le
    (fun c => source_pole_le d q H hq (selection c))
    (fun c => source_additive_weight_le d q H hq (selection c))
    (row_order_sum_le d q H hq) hdelta (row_weight_sum_eq_mean d q H hq hHR) hcleared
  have hw0 : 0 < (d.B.w0 : ℝ) := by exact_mod_cast d.B.w0_pos
  have hr : 0 ≤ omegaGridRadiusCoefficient basePoint :=
    (by norm_num : (0 : ℝ) ≤ 1).trans (omegaGridRadiusCoefficient_one_le basePoint)
  have hK : (d.N : ℝ)^2 = (d.B.K : ℝ) := by exact_mod_cast d.square.symm
  have qBudget := commonPolePower_quadratic_budget growthBase_one_le (le_refl (1 : ℝ))
    hr hHR hw0 hNr
  rw [mul_one, hK] at qBudget
  have qBound : omegaQuadraticCost (growthBase : ℝ) 1 (omegaGridRadiusCoefficient basePoint) *
      (d.B.K : ℝ) / (d.B.w0 : ℝ) +
      omegaQuadraticCost (growthBase : ℝ) 1 (omegaGridRadiusCoefficient basePoint) * d.B.K / H ≤
        1000 * (d.B.K : ℝ) / (d.B.w0 : ℝ) + 1000 * (d.B.K : ℝ) / H := by
    gcongr <;> exact quadraticCost_bound
  have hl := grid_logweight_cost_le basePoint hNr
  rw [hK] at hl
  have hwCost : Real.log (omegaWeightCost basePoint * (d.B.K : ℝ)) ≤
      Real.log (256 * (d.B.K : ℝ)) := by
    apply Real.log_le_log (mul_pos (zero_lt_one.trans_le fixedWeightCost_one_le)
      (by exact_mod_cast d.B.K_pos))
    exact mul_le_mul_of_nonneg_right weightCost_bound (Nat.cast_nonneg _)
  have hlog := div_le_div_of_nonneg_right (hl.trans hwCost) hX.le
  have hn := div_le_div_of_nonneg_right (Real.log_le_log (norm_pos_iff.mpr hdet) hnorm)
    (mul_nonneg (Nat.cast_nonneg (Fintype.card (Row d q (H : ℝ)))) hHR.le)
  have hc : -(Real.log 2/4)* (d.P.eta^2) * (Fintype.card (Row d q H) : ℝ)/
      ((H : ℝ)*(realWeightedSimplex (MatrixArithmetic.logWeights q) ((d.P.A : ℝ)*H)).card) =
      -collisionRate d q H := by
    unfold collisionRate collisionConstant rowCount MatrixCounting.lowIndexCount
    ring
  change Real.log ‖(clearedMatrix d p q H selection).det‖ /
    (rowCount d q H * H) ≤ _ at ha
  rw [hc] at ha
  apply hn.trans
  apply ha.trans
  unfold taggedCost boundedAnalyticCost remainder tagCount
  simp only [add_div] at hlog ⊢
  linarith only [hlog, qBudget, qBound]

end LemniscateDyadic.SiegelLandau
