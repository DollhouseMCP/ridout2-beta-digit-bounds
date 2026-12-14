import QuadraticPi.LemniscateIrrationalityExponent

noncomputable section

namespace LemniscateDyadic

open scoped BigOperators Topology
open Filter
open QuadraticPi
open OAI.PiExponent LemniscateDataConstruction LemniscateExponentConditional
open LemniscateAnalytic LemniscateAnalyticRowData LemniscateAnalyticRemainder
open LemniscateTranslatedDeterminant LemniscateDisplacement LemniscateSameMinorBound

/-- The scalar data use the exponent of the parameter gap. The displacement
cost uses the actual exponent of the approximations. -/
def analyticCost {nuEff : ℝ} (d : ScalarData nuEff fixedCost) (nu wmin : ℝ) : ℝ :=
  fixedCost * (d.B.K : ℝ) / (d.B.w0 : ℝ) + Real.log 2 / (d.B.v0 : ℝ) +
    (nu + Real.log (fixedWeightCost * (d.B.K : ℝ))) / wmin

/-- The upstream proof of the finite bound uses only nonnegativity of the
displacement exponent once the scalar data and norm transport are fixed. -/
theorem explicit_bound_of_norm_transfer {nuEff : ℝ} (nu : ℝ) (hnu : 0 ≤ nu)
    (d : ScalarData nuEff fixedCost) (p : Fin d.B.m → ℤ) (q : Fin d.B.m → ℕ)
    (wmin : ℝ) (hq : ∀ i, 2 ≤ q i) (hmin : 0 < wmin)
    (hwmin : ∀ i, wmin ≤ MatrixArithmetic.logWeights q i)
    (herr : ∀ i, |Lemniscate.Omega-(p i : ℝ)/q i| ≤ (q i : ℝ)^(-nu))
    (H : ℝ) (hH : 0 < H) (S : ℕ)
    (selection : Row d q H → Column d q H)
    (hdet : (minor d p q S H selection).det ≠ 0)
    (htransfer : ‖(minor d p q S H selection).det‖ ≤
      omegaInverseConstant^(Nat.ceil (H/(d.B.w0 : ℝ))*Fintype.card (Row d q H))*
        ‖(clearedMinor d p q H selection).det‖) :
    Real.log ‖(minor d p q S H selection).det‖/(rowCount d q H*H) ≤
      analyticCost d nu wmin + remainder d q H +
        max (-collisionRate d q H)
          (-nu*((d.P.A : ℝ)*(1-d.P.eta)-mean d q H)) := by
  classical
  have hN := gridSide_one_le d
  have hnr : (1 : ℝ) ≤ d.N := by exact_mod_cast hN
  have hrows := row_card_pos d q H hq hH
  have hU := omegaInverseConstant_one_le
  have hUp : 0 < omegaInverseConstant := lt_of_lt_of_le zero_lt_one hU
  have hcleared : (clearedMinor d p q H selection).det ≠ 0 := by
    intro hz
    rw [hz, norm_zero, mul_zero] at htransfer
    exact hdet (norm_eq_zero.mp (le_antisymm htransfer (norm_nonneg _)))
  have hdelta : ∀ r i, ‖gridDelta p q (rowGrid d q H r) Lemniscate.Omega i‖ ≤
      Real.exp ((Real.log (Real.sqrt 2*d.N)+nu)-nu*MatrixArithmetic.logWeights q i) := by
    intro r
    apply gridDelta_exp_bound p q (rowGrid d q H r) Lemniscate.Omega nu hN hnu
      (fun i => (by have := hq i; omega))
    intro i
    simpa only [abs_sub_comm] using herr i
  have ha := displaced_determinant_log_bound hrows hN basePoint
    (Nat.ceil (H/(d.B.w0 : ℝ))) (rowGrid d q H) (rowOrder d q H)
    (fun c => LemniscateDeterminant.xDegree (selection c))
    (fun c => LemniscateDeterminant.yDegree (selection c))
    (fun c => LemniscateDeterminant.additiveDegree (selection c))
    (MatrixArithmetic.logWeights q) H (Real.log (Real.sqrt 2*d.N)+nu) nu wmin
    d.B.v0 d.P.A d.P.eta (mean d q H) (rowBeta d q H)
    (fun r => gridDelta p q (rowGrid d q H r) Lemniscate.Omega)
    hH (gridDelta_cost_nonneg nu hN hnu) hnu hmin hwmin
    (by exact_mod_cast d.P.A_pos.le) d.P.eta_pos.le
    (fun c => source_pole_le d q H hq (selection c))
    (fun c => source_additive_weight_le d q H hq (selection c))
    (row_order_sum_le d q H hq) hdelta (row_weight_sum_eq_mean d q H hq hH) hcleared
  have ht := normalized_log_le_of_norm_bound
    (minor d p q S H selection).det (clearedMinor d p q H selection).det
    omegaInverseConstant H (Nat.ceil (H/(d.B.w0 : ℝ))) (Fintype.card (Row d q H))
    hdet hcleared hUp hH hrows htransfer
  have hw0 : 0 < (d.B.w0 : ℝ) := by exact_mod_cast d.B.w0_pos
  have hb := final_holomorphic_budget basePoint (nu := nu) hU hH hw0 hmin hnr
  have hK : (d.N : ℝ)^2 = (d.B.K : ℝ) := by exact_mod_cast d.square.symm
  rw [hK] at hb
  change Real.log ‖(clearedMinor d p q H selection).det‖ / (rowCount d q H*H) ≤ _ at ha
  have hc : -(Real.log 2/4)*d.P.eta^2*(Fintype.card (Row d q H) : ℝ)/
      (H*(realWeightedSimplex (MatrixArithmetic.logWeights q) ((d.P.A : ℝ)*H)).card) =
      -collisionRate d q H := by
    unfold collisionRate collisionConstant rowCount MatrixCounting.lowIndexCount
    ring
  rw [hc] at ha
  unfold analyticCost remainder fixedCost fixedWeightCost tagCount
  change Real.log ‖(minor d p q S H selection).det‖/(rowCount d q H*H) ≤ _ at ht
  simp only [rowCount] at ha ht ⊢
  apply ht.trans
  apply (add_le_add ha (le_refl (((Nat.ceil (H/(d.B.w0 : ℝ)) : ℝ)/H)*
    Real.log omegaInverseConstant))).trans
  convert! (add_le_add hb (le_refl (Real.log 2/(d.B.v0 : ℝ) +
    Collision.collisionRemainder (Fintype.card (Row d q H)) H +
    max (-collisionRate d q H) (-nu*((d.P.A : ℝ)*(1-d.P.eta)-mean d q H)) +
    Real.log ((MatrixTranslation.transverseIndices (MatrixArithmetic.logWeights q) H).card : ℝ)/H)))
    using 1 <;> (ring_nf <;> rfl)


/-- The relaxed estimate on the selected minor, eventually in the cutoff. -/
theorem eventual_analytic_bound {nuEff : ℝ} (nu : ℝ) (hnu : 0 ≤ nu)
    (d : ScalarData nuEff fixedCost) (p : Fin d.B.m → ℤ) (q : Fin d.B.m → ℕ)
    (wmin : ℝ) (hq : ∀ i, 2 ≤ q i) (hmin : 0 < wmin)
    (hwmin : ∀ i, wmin ≤ MatrixArithmetic.logWeights q i)
    (herr : ∀ i, |Lemniscate.Omega - (p i : ℝ) / q i| ≤ (q i : ℝ) ^ (-nu)) :
    ∃ err : ℝ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ H : ℕ in atTop, ∀ S : ℕ, (H : ℝ) ≤ (S : ℝ) * (d.B.v0 : ℝ) →
        ∀ selection : Row d q H → Column d q H,
          (minor d p q S H selection).det ≠ 0 →
            Real.log ‖(minor d p q S H selection).det‖ / (rowCount d q H * H) ≤
              analyticCost d nu wmin + err H +
                max (-collisionRate d q H) (-nu * ((d.P.A : ℝ) * (1 - d.P.eta) - mean d q H)) := by
  refine ⟨remainder d q, tendsto_remainder d q hq, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with H hH
  intro S hS selection hdet
  exact explicit_bound_of_norm_transfer nu hnu d p q wmin hq hmin hwmin herr
    (H : ℝ) (by exact_mod_cast hH) S selection hdet
    (LemniscateIrrationalityExponent.norm_actual_minor_le d p q H S hq hS selection)

end LemniscateDyadic
