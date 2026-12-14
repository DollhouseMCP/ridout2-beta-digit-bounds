import LemniscateDyadic.GaussianTransport

noncomputable section

namespace LemniscateDyadic.GaussianProof

open QuadraticPi OAI.PiExponent
open LemniscateDataConstruction LemniscateExponentConditional
open LemniscateAnalytic LemniscateAnalyticRowData LemniscateAnalyticRemainder
open LemniscateTranslatedDeterminant LemniscateDisplacement
open LemniscateSameMinorBound
open scoped BigOperators

theorem analytic_bound {nuEff : ℝ} (nu : ℝ) (hnu : 0 ≤ nu)
    (d : ScalarData nuEff fixedCost) (p q : Fin d.B.m → GaussianInt)
    (wmin : ℝ) (hq : ∀ i, 2 ≤ modulus (q i)) (hmin : 0 < wmin)
    (hwmin : ∀ i, wmin ≤ MatrixArithmetic.logWeights (weightProxy q) i)
    (herr : ∀ i, ‖(Lemniscate.Omega : ℂ) - (p i : ℂ) / (q i : ℂ)‖ ≤ modulus (q i) ^ (-nu))
    (H : ℝ) (hH : 0 < H) (S : ℕ)
    (selection : Row d (weightProxy q) H → Column d (weightProxy q) H)
    (hdet : (minor d p q S H selection).det ≠ 0)
    (htransfer : ‖(minor d p q S H selection).det‖ ≤
      omegaInverseConstant^(Nat.ceil (H/(d.B.w0 : ℝ))*Fintype.card (Row d (weightProxy q) H))*
        ‖(displacedMinor d p q H selection).det‖) :
    Real.log ‖(minor d p q S H selection).det‖/(rowCount d (weightProxy q) H*H) ≤
      analyticCost d (2 * nu) wmin + remainder d (weightProxy q) H +
        max (-collisionRate d (weightProxy q) H)
          (-nu*((d.P.A : ℝ)*(1-d.P.eta)-mean d (weightProxy q) H)) := by
  classical
  have hN := gridSide_one_le d
  have hnr : (1 : ℝ) ≤ d.N := by exact_mod_cast hN
  have hQ := weightProxy_two_le hq
  have hrows := row_card_pos d (weightProxy q) H hQ hH
  have hU := omegaInverseConstant_one_le
  have hUp : 0 < omegaInverseConstant := lt_of_lt_of_le zero_lt_one hU
  have hcleared : (displacedMinor d p q H selection).det ≠ 0 := by
    intro hz
    rw [hz, norm_zero, mul_zero] at htransfer
    exact hdet (norm_eq_zero.mp (le_antisymm htransfer (norm_nonneg _)))
  have hdelta := displacement_bound p q nu hnu hN hq herr
  have ha := displaced_determinant_log_bound hrows hN basePoint
    (Nat.ceil (H/(d.B.w0 : ℝ))) (rowGrid d (weightProxy q) H) (rowOrder d (weightProxy q) H)
    (fun c => LemniscateDeterminant.xDegree (selection c))
    (fun c => LemniscateDeterminant.yDegree (selection c))
    (fun c => LemniscateDeterminant.additiveDegree (selection c))
    (MatrixArithmetic.logWeights (weightProxy q)) H (Real.log (Real.sqrt 2*d.N)+2*nu) nu wmin
    d.B.v0 d.P.A d.P.eta (mean d (weightProxy q) H) (rowBeta d (weightProxy q) H)
    (fun r => displacement p q r.1)
    hH (gridDelta_cost_nonneg (2 * nu) hN (by positivity)) hnu hmin hwmin
    (by exact_mod_cast d.P.A_pos.le) d.P.eta_pos.le
    (fun c => source_pole_le d (weightProxy q) H hQ (selection c))
    (fun c => source_additive_weight_le d (weightProxy q) H hQ (selection c))
    (row_order_sum_le d (weightProxy q) H hQ) (fun r => hdelta r.1) (row_weight_sum_eq_mean d (weightProxy q) H hQ hH) hcleared
  have ht := normalized_log_le_of_norm_bound
    (minor d p q S H selection).det (displacedMinor d p q H selection).det
    omegaInverseConstant H (Nat.ceil (H/(d.B.w0 : ℝ))) (Fintype.card (Row d (weightProxy q) H))
    hdet hcleared hUp hH hrows htransfer
  have hw0 : 0 < (d.B.w0 : ℝ) := by exact_mod_cast d.B.w0_pos
  have hb := final_holomorphic_budget basePoint (nu := 2 * nu) hU hH hw0 hmin hnr
  have hK : (d.N : ℝ)^2 = (d.B.K : ℝ) := by exact_mod_cast d.square.symm
  rw [hK] at hb
  change Real.log ‖(displacedMinor d p q H selection).det‖ / (rowCount d (weightProxy q) H*H) ≤ _ at ha
  have hc : -(Real.log 2/4)*d.P.eta^2*(Fintype.card (Row d (weightProxy q) H) : ℝ)/
      (H*(realWeightedSimplex (MatrixArithmetic.logWeights (weightProxy q)) ((d.P.A : ℝ)*H)).card) =
      -collisionRate d (weightProxy q) H := by
    unfold collisionRate collisionConstant rowCount MatrixCounting.lowIndexCount
    ring
  rw [hc] at ha
  unfold analyticCost remainder fixedCost fixedWeightCost tagCount
  change Real.log ‖(minor d p q S H selection).det‖/(rowCount d (weightProxy q) H*H) ≤ _ at ht
  simp only [rowCount] at ha ht ⊢
  apply ht.trans
  apply (add_le_add ha (le_refl (((Nat.ceil (H/(d.B.w0 : ℝ)) : ℝ)/H)*
    Real.log omegaInverseConstant))).trans
  convert! (add_le_add hb (le_refl (Real.log 2/(d.B.v0 : ℝ) +
    Collision.collisionRemainder (Fintype.card (Row d (weightProxy q) H)) H +
    max (-collisionRate d (weightProxy q) H) (-nu*((d.P.A : ℝ)*(1-d.P.eta)-mean d (weightProxy q) H)) +
    Real.log ((MatrixTranslation.transverseIndices (MatrixArithmetic.logWeights (weightProxy q)) H).card : ℝ)/H)))
    using 1 <;> (ring_nf <;> rfl)


end LemniscateDyadic.GaussianProof
