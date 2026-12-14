import LemniscateDyadic.GaussianEntry
import LemniscateDyadic.Arithmetic
import LemniscateDyadic.GaussianIntegers

noncomputable section

namespace LemniscateDyadic.GaussianProof

open QuadraticPi OAI.PiExponent
open LemniscateDataConstruction LemniscateExponentConditional
open LemniscateAnalyticRowData LemniscateDeterminant MatrixArithmetic
open scoped BigOperators

private theorem column_ext {m : ℕ} {w0 H : ℝ} {w : Fin m → ℝ}
    {u v : LemniscateDeterminant.Column w0 w H}
    (ha : xDegree u = xDegree v) (hb : yDegree u = yDegree v)
    (hτ : ∀ i, additiveDegree u i = additiveDegree v i) : u = v := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  exact Fin.cases ha (Fin.cases hb hτ) i

private def lowerColumn {m : ℕ} {w0 H : ℝ} {w : Fin m → ℝ}
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i)
    (u : LemniscateDeterminant.Column w0 w H)
    (τ : Fin m → ℕ) (hτ : ∀ i, τ i ≤ additiveDegree u i) :
    LemniscateDeterminant.Column w0 w H := by
  let a : Fin (m + 1 + 1) → ℕ := Fin.cases (xDegree u) (Fin.cases (yDegree u) τ)
  refine ⟨⟨a, ?_⟩, yDegree_le_one u⟩
  apply (InterpolationMatrix.column_mem_iff (by positivity : 0 < 2 * w0)
    (Fin.cases (by positivity : 0 < 3 * w0) hw) a).2
  have hs := source_weight_le hw0 hw u
  have hsum : ∑ i, w i * (τ i : ℝ) ≤ ∑ i, w i * (additiveDegree u i : ℝ) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hτ i) (hw i).le
  simp only [a, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ]
  linarith

private abbrev RowIndex {m : ℕ} (N : ℕ) (v0 theta H : ℝ) (q : Fin m → ℕ) :=
  LemniscateDeterminant.Row N v0 theta (logWeights q) H

private abbrev LabelIndex {m : ℕ} (N : ℕ) (w0 H : ℝ) (q : Fin m → ℕ) :=
  Label N w0 (logWeights q) H

private def coeffRow {m N : ℕ} {w0 v0 theta H : ℝ} {Q : Fin m → ℕ}
    (d : ClearingData m) (c : Fin m → GaussianInt) (r : RowIndex N v0 theta H Q)
    (t : LabelIndex N w0 H Q) : GaussianInt :=
  if t.1 = r.1 then
    denominatorRowCoeff d c (r.2.1 0) (xDegree t.2) (yDegree t.2)
      (fun i => r.2.1 i.succ) (additiveDegree t.2)
  else 0

private def coeffColumn {m N : ℕ} {w0 H : ℝ} {Q : Fin m → ℕ}
    (d : ClearingData m) (p : Fin m → GaussianInt) (t : LabelIndex N w0 H Q)
    (u : LemniscateDeterminant.Column w0 (logWeights Q) H) : GaussianInt :=
  if xDegree t.2 = xDegree u ∧ yDegree t.2 = yDegree u ∧
      (∀ i, additiveDegree t.2 i ≤ additiveDegree u i) then
    denominatorColumnCoeff d (fun i => gridInteger N t.1 * p i)
      (additiveDegree t.2) (additiveDegree u)
  else 0

private theorem sum_labels_eq {m N : ℕ} {w0 v0 theta H : ℝ}
    {Q : Fin m → ℕ} (hq : ∀ i, 2 ≤ Q i) (hw0 : 0 < w0)
    (r : RowIndex N v0 theta H Q)
    (u : LemniscateDeterminant.Column w0 (logWeights Q) H)
    (d : ClearingData m) (p : Fin m → GaussianInt) (base : GaussianInt)
    (c : Fin m → GaussianInt) (n : Fin m → ℕ) :
    (∑ t : LabelIndex N w0 H Q,
      (base ^ exponent n (fun i => r.2.1 i.succ) (additiveDegree t.2) *
        coeffRow d c r t) * coeffColumn d p t u) =
      ∑ τ : (∀ i, Fin (additiveDegree u i + 1)),
        (base ^ exponent n (fun i => r.2.1 i.succ) (fun i => τ i) *
          denominatorRowCoeff d c (r.2.1 0) (xDegree u) (yDegree u) (fun i => r.2.1 i.succ)
            (fun i => τ i)) *
        denominatorColumnCoeff d (fun i => gridInteger N r.1 * p i) (fun i => τ i) (additiveDegree u) := by
  classical
  let good (t : LabelIndex N w0 H Q) : Prop :=
    t.1 = r.1 ∧ xDegree t.2 = xDegree u ∧ yDegree t.2 = yDegree u ∧
      (∀ i, additiveDegree t.2 i ≤ additiveDegree u i)
  let f (τ : ∀ i, Fin (additiveDegree u i + 1)) : LabelIndex N w0 H Q :=
    (r.1, lowerColumn hw0 (fun i => ceil_log_weight_pos (hq i)) u
      (fun i => τ i) (fun i => Nat.le_of_lt_succ (τ i).isLt))
  have hf (τ : ∀ i, Fin (additiveDegree u i + 1)) : good (f τ) :=
    ⟨rfl, rfl, rfl, fun i => Nat.le_of_lt_succ (τ i).isLt⟩
  have hrestrict :
      (∑ t ∈ Finset.univ.filter good,
        (base ^ exponent n (fun i => r.2.1 i.succ) (additiveDegree t.2) *
          coeffRow d c r t) * coeffColumn d p t u) =
      ∑ t : LabelIndex N w0 H Q,
        (base ^ exponent n (fun i => r.2.1 i.succ) (additiveDegree t.2) *
          coeffRow d c r t) * coeffColumn d p t u := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro t _ ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, good] at ht
    by_cases hg : t.1 = r.1
    · have hz : ¬ (xDegree t.2 = xDegree u ∧ yDegree t.2 = yDegree u ∧
          (∀ i, additiveDegree t.2 i ≤ additiveDegree u i)) := fun h => ht ⟨hg, h⟩
      simp [coeffColumn, ite_eq_right hz]
    · simp [coeffRow, hg]
  rw [← hrestrict]
  symm
  apply Finset.sum_bij (fun τ _ => f τ)
  · intro τ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf τ⟩
  · intro τ _ σ _ h
    funext i
    have hi := congrArg (fun t : LabelIndex N w0 H Q => additiveDegree t.2 i) h
    exact Fin.ext hi
  · intro t ht
    have hg := (Finset.mem_filter.mp ht).2
    refine ⟨fun i => ⟨additiveDegree t.2 i, Nat.lt_succ_of_le (hg.2.2.2 i)⟩,
      Finset.mem_univ _, ?_⟩
    exact Prod.ext hg.1.symm (column_ext hg.2.1.symm hg.2.2.1.symm (fun _ => rfl))
  · intro τ _
    simp only [coeffRow, coeffColumn, ite_eq_left (hf τ).1, ite_eq_left (hf τ).2]
    rfl

/-- Each entry uses the original Gaussian denominators and numerators.
The weights determine the truncation orders and coefficient ranges. -/
def clearedMinor {ν cost : ℝ} (d : ScalarData ν cost) (S : ℕ) (H : ℝ)
    (p q : Fin d.B.m → GaussianInt)
    (sel : Row d (weightProxy q) H → Column d (weightProxy q) H) :
    Matrix (Row d (weightProxy q) H) (Row d (weightProxy q) H) GaussianInt :=
  let T := localLogOrders (weightProxy q) (1 / (d.B.theta : ℝ)) d.B.v0
  let e (i : Fin d.B.m) := ⌊H / logWeights (weightProxy q) i⌋₊
  fun r u => clearedEntry (clearingData S T e)
    (fun i => gridInteger d.N r.1 * p i) q (r.2.1 0) (xDegree (sel u)) (yDegree (sel u))
    (fun i => r.2.1 i.succ) (additiveDegree (sel u))

theorem denominator_power_dvd {ν cost : ℝ} (d : ScalarData ν cost) (S : ℕ) (H : ℝ)
    (p q c : Fin d.B.m → GaussianInt) (hq : ∀ i, 2 ≤ modulus (q i))
    (base : GaussianInt) (n : Fin d.B.m → ℕ) (hqn : ∀ i, q i = c i * base ^ n i)
    (sel : Row d (weightProxy q) H → Column d (weightProxy q) H) (L : ℕ)
    (hL : ∀ g : Row d (weightProxy q) H →
      Label d.N (d.B.w0 : ℝ) (logWeights (weightProxy q)) H, Function.Injective g →
      (∀ r i, r.2.1 i.succ ≤ additiveDegree (g r).2 i) →
      L ≤ ∑ r, exponent n (fun i => r.2.1 i.succ) (additiveDegree (g r).2)) :
    base ^ L ∣ (clearedMinor d S H p q sel).det := by
  classical
  let Q := weightProxy q
  let T := localLogOrders Q (1 / (d.B.theta : ℝ)) d.B.v0
  let e₀ (i : Fin d.B.m) := ⌊H / logWeights Q i⌋₊
  let data := clearingData S T e₀
  let R := Row d Q H
  let J := Label d.N (d.B.w0 : ℝ) (logWeights Q) H
  let e (r : R) (t : J) := exponent n (fun i => r.2.1 i.succ) (additiveDegree t.2)
  let v (t : J) (s : R) := coeffColumn data p t (sel s)
  have hw0 : 0 < (d.B.w0 : ℝ) := by exact_mod_cast d.B.w0_pos
  have hQ := weightProxy_two_le hq
  have hmat : clearedMinor d S H p q sel =
      fun r => ∑ t : J, (base ^ e r t * coeffRow data c r t) • v t := by
    apply Matrix.ext
    intro r s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, v]
    rw [sum_labels_eq hQ hw0]
    exact denominator_expansion data _ q c base n hqn _ _ _ _ _
      (column_coordinate_le_floor hw0 (fun i => ceil_log_weight_pos (hQ i)) (sel s))
  rw [hmat]
  apply supported_power_dvd_det base L e (coeffRow data c) v
  intro g hg hs
  apply hL g hg
  intro r i
  by_contra! h
  apply hs r
  unfold coeffRow
  split
  · exact denominatorRowCoeff_eq_zero _ _ _ _ _ _ _ (fun hall => (not_le_of_gt h) (hall i))
  · rfl

private def qScale {m : ℕ} (q : Fin m → GaussianInt) (α : Fin m → ℕ) : ℂ :=
  ∏ i, (q i : ℂ) ^ α i

private theorem qScale_ne_zero {m : ℕ} {q : Fin m → GaussianInt} (hq : ∀ i, q i ≠ 0)
    (α : Fin m → ℕ) : qScale q α ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (GaussianInt.toComplex_eq_zero.not.mpr (hq i))

private theorem log_qScale {m : ℕ} {q : Fin m → GaussianInt} (hq : ∀ i, q i ≠ 0)
    (α : Fin m → ℕ) : Real.log ‖qScale q α‖ = ∑ i, (α i : ℝ) * Real.log (modulus (q i)) := by
  unfold qScale
  rw [norm_prod, Real.log_prod]
  · simp only [norm_pow, Real.log_pow]
  · exact fun i _ => norm_ne_zero_iff.mpr (pow_ne_zero _ (GaussianInt.toComplex_eq_zero.not.mpr (hq i)))

private theorem map_minor_det {ν cost : ℝ} (d : ScalarData ν cost) (S : ℕ) (H : ℝ)
    (p q : Fin d.B.m → GaussianInt) (hq : ∀ i, 2 ≤ modulus (q i))
    (sel : Row d (weightProxy q) H → Column d (weightProxy q) H) :
    GaussianInt.toComplex (clearedMinor d S H p q sel).det =
      (∏ r : Row d (weightProxy q) H,
        (denominator (weightProxy q) (truncationOrders (weightProxy q) (1 / (d.B.theta : ℝ)) d.B.v0) H : ℂ) /
          qScale q (fun i => r.2.1 i.succ)) *
        (∏ r, qScale q (additiveDegree (sel r))) * (minor d p q S H sel).det := by
  classical
  let Q := weightProxy q
  let f := GaussianInt.toComplex
  let T := localLogOrders Q (1 / (d.B.theta : ℝ)) d.B.v0
  let e (i : Fin d.B.m) := ⌊H / logWeights Q i⌋₊
  have hw0 : 0 < (d.B.w0 : ℝ) := by exact_mod_cast d.B.w0_pos
  have hq0 (i : Fin d.B.m) : q i ≠ 0 := by
    intro hz
    have h := hq i
    norm_num [modulus, hz, GaussianInt.toComplex_zero] at h
  have hentry (r s : Row d Q H) :
      f (clearedMinor d S H p q sel r s) =
        ((denominator Q (truncationOrders Q (1 / (d.B.theta : ℝ)) d.B.v0) H : ℂ) /
          qScale q (fun i => r.2.1 i.succ)) *
        (qScale q (additiveDegree (sel s)) * minor d p q S H sel r s) := by
    have hh := map_clearedEntry S T e (fun i => gridInteger d.N r.1 * p i) q hq0
      (r.2.1 0) (xDegree (sel s)) (yDegree (sel s))
      (fun i => r.2.1 i.succ) (additiveDegree (sel s))
      (column_coordinate_le_floor hw0 (fun i => ceil_log_weight_pos (weightProxy_two_le hq i)) (sel s))
    change f (clearedMinor d S H p q sel r s) = _ at hh
    rw [hh]
    change _ = _ * (_ * MvPowerSeries.coeff (InterpolationMatrix.exponentVector r.2.val)
      (LemniscateInterpolationMatrix.truncatedJet S (center d.N p q r.1) T
        (MvPolynomial.monomial (InterpolationMatrix.exponentVector (sel s).val.val) 1)))
    rw [coeff_truncatedJet]
    simp only [GaussianInt.toComplex_mul, gridInteger_cast, qScale, center,
      xDegree, yDegree, additiveDegree, clearingData, denominator, Complex.ofReal_prod,
      Complex.ofReal_pow, Complex.ofReal_natCast, e, T, localLogOrders, Nat.add_sub_cancel]
    ring
  rw [f.map_det]
  change ((clearedMinor d S H p q sel).map f).det = _
  rw [show (clearedMinor d S H p q sel).map f = _ from Matrix.ext hentry,
    det_row_column_scale]

theorem cleared_det_ne_zero {ν cost : ℝ} (d : ScalarData ν cost) (S : ℕ) (H : ℝ)
    (p q : Fin d.B.m → GaussianInt) (hq : ∀ i, 2 ≤ modulus (q i))
    (sel : Row d (weightProxy q) H → Column d (weightProxy q) H)
    (hdet : (minor d p q S H sel).det ≠ 0) :
    (clearedMinor d S H p q sel).det ≠ 0 := by
  classical
  let Q := weightProxy q
  have hq0 (i : Fin d.B.m) : q i ≠ 0 := by
    intro he
    have h := hq i
    norm_num [modulus, he, GaussianInt.toComplex_zero] at h
  intro hzero
  have hmap := map_minor_det d S H p q hq sel
  rw [hzero, map_zero] at hmap
  have hD := denominator_pos Q (truncationOrders Q (1 / (d.B.theta : ℝ)) d.B.v0) H
  exact (mul_ne_zero (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun _ _ =>
        div_ne_zero (by exact_mod_cast hD.ne') (qScale_ne_zero hq0 _))
      (Finset.prod_ne_zero_iff.mpr fun _ _ => qScale_ne_zero hq0 _)) hdet) hmap.symm

private theorem sum_exponent_lower {m : ℕ} {w : Fin m → ℝ} {H wmin U : ℝ}
    (base : GaussianInt) (n β τ : Fin m → ℕ) (hβτ : ∀ i, β i ≤ τ i)
    (hmin : 0 < wmin) (hwmin : ∀ i, wmin ≤ w i) (hU : 0 ≤ U)
    (hτ : weight w τ ≤ H) (hn : ∀ i, U * (w i - 2) ≤ (n i : ℝ) * Real.log (modulus base)) :
    U * (weight w τ - weight w β) - 2 * U * H / wmin ≤
      (exponent n β τ : ℝ) * Real.log (modulus base) := by
  have hone : (∑ i, ((τ i - β i : ℕ) : ℝ)) ≤ H / wmin := by
    apply (le_div_iff₀ hmin).2
    rw [mul_comm, Finset.mul_sum]
    apply le_trans _ hτ
    apply Finset.sum_le_sum
    intro i _
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le (τ i) (β i)) hmin.le).trans
      (mul_le_mul_of_nonneg_right (hwmin i) (Nat.cast_nonneg _))
  calc
    _ ≤ U * (weight w τ - weight w β) - 2 * U * ∑ i, ((τ i - β i : ℕ) : ℝ) := by
      rw [mul_div_assoc]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left hone (by positivity : 0 ≤ 2 * U)) _
    _ = ∑ i, U * (w i - 2) * ((τ i - β i : ℕ) : ℝ) := by
      simp only [weight, ← Finset.sum_sub_distrib, Finset.mul_sum, Nat.cast_sub (hβτ _)]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i, (n i : ℝ) * Real.log (modulus base) * ((τ i - β i : ℕ) : ℝ) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hn i) (Nat.cast_nonneg _)
    _ = _ := by
      simp only [exponent, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem weighted_assignment_exponent {ν cost : ℝ} (d : ScalarData ν cost)
    (q : Fin d.B.m → ℕ) (hq : ∀ i, 2 ≤ q i) {H wmin : ℝ}
    (hH : 0 < H) (hmin : 0 < wmin) (hwmin : ∀ i, wmin ≤ logWeights q i)
    {J : Type} [Fintype J] (τ : J → Fin d.B.m → ℕ)
    (hτ : ∀ t, weight (logWeights q) (τ t) ≤ H)
    (hcard : (Fintype.card {t : J // weight (logWeights q) (τ t) ≤ (d.P.A : ℝ) * H} : ℝ) ≤
      d.P.eta * rowCount d q H)
    (base : GaussianInt) (hb : 1 < modulus base) (u : ℝ) (hu : 0 ≤ u) (n : Fin d.B.m → ℕ)
    (hn : ∀ i, u * (logWeights q i - 2) ≤ (n i : ℝ) * Real.log (modulus base))
    (g : Row d q H → J) (hg : Function.Injective g)
    (hsup : ∀ r i, r.2.1 i.succ ≤ τ (g r) i) :
    ⌈rowCount d q H * H * (u * ((d.P.A : ℝ) * (1 - d.P.eta) - mean d q H) -
        2 * u / wmin) / Real.log (modulus base)⌉₊ ≤
      ∑ r, exponent n (fun i => r.2.1 i.succ) (τ (g r)) := by
  have hw (i : Fin d.B.m) : 0 < logWeights q i := ceil_log_weight_pos (hq i)
  have hlog : 0 < Real.log (modulus base) := Real.log_pos hb
  have hsum := assignment_weight_lower g hg (fun t => weight (logWeights q) (τ t))
    (fun _ => Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _))
    (mul_nonneg d.P.A_pos.le hH.le) hcard
  have hWb : (∑ r : Row d q H, weight (logWeights q) (fun i => r.2.1 i.succ)) =
      rowCount d q H * H * mean d q H := by
    simpa only [weight, rowCount, LemniscateAnalyticRowData.rowBeta,
      LemniscateTranslatedDeterminant.indexWeight, MatrixTranslationBounds.weight,
      InterpolationMatrix.exponentVector_apply, mul_comm] using
      LemniscateAnalyticRowData.row_weight_sum_eq_mean d q H hq hH
  have hrow (r : Row d q H) := sum_exponent_lower base n (fun i => r.2.1 i.succ)
    (τ (g r)) (hsup r) hmin hwmin hu (hτ _) hn
  have hh := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) => hrow r)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hWb] at hh
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ hlog).2
  push_cast
  change (1 - d.P.eta) * rowCount d q H * ((d.P.A : ℝ) * H) ≤ _ at hsum
  change u * ((∑ r : Row d q H, weight (logWeights q) (τ (g r))) -
    rowCount d q H * H * mean d q H) - rowCount d q H * (2 * u * H / wmin) ≤ _ at hh
  calc
    _ = u * ((1 - d.P.eta) * rowCount d q H * ((d.P.A : ℝ) * H) -
          rowCount d q H * H * mean d q H) - rowCount d q H * (2 * u * H / wmin) := by ring
    _ ≤ _ := (sub_le_sub_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hsum _) hu) _).trans hh

set_option maxHeartbeats 650000 in
theorem lower_of_cleared_norm {ν cost : ℝ} (d : ScalarData ν cost)
    (p q : Fin d.B.m → GaussianInt) (hq : ∀ i, 2 ≤ modulus (q i))
    (wmin H : ℝ) (hwmin : 0 < wmin) (hH : 0 < H)
    (hw : ∀ i, wmin ≤ logWeights (weightProxy q) i)
    (S : ℕ) (sel : Row d (weightProxy q) H → Column d (weightProxy q) H)
    (hdet : (minor d p q S H sel).det ≠ 0) (gain : ℝ)
    (hgain : gain * (rowCount d (weightProxy q) H * H) ≤
      Real.log ‖((clearedMinor d S H p q sel).det : ℂ)‖) :
    -1 + mean d (weightProxy q) H + gain -
      (arithmeticError d (weightProxy q) wmin + (d.B.theta : ℝ) / wmin) ≤
      Real.log ‖(minor d p q S H sel).det‖ / (rowCount d (weightProxy q) H * H) := by
  classical
  let Q := weightProxy q
  let R := Row d Q H
  let M := rowCount d Q H
  let F := 1 / (d.B.theta : ℝ)
  let D := denominator Q (truncationOrders Q F d.B.v0) H
  have hD := denominator_pos Q (truncationOrders Q F d.B.v0) H
  have hQ := weightProxy_two_le hq
  have hv : 0 < (d.B.v0 : ℝ) := by exact_mod_cast d.B.v0_pos
  have hθ : 0 < (d.B.theta : ℝ) := by exact_mod_cast d.B.theta_pos
  have hM : 0 < M := by
    change 0 < (Fintype.card R : ℝ)
    exact_mod_cast row_card_pos d Q H hQ hH
  have hMH := mul_pos hM hH
  have hq0 (i : Fin d.B.m) : q i ≠ 0 := by
    intro hz
    have h := hq i
    norm_num [modulus, hz, GaussianInt.toComplex_zero] at h
  let r (j : R) := (D : ℂ) / qScale q (fun i => j.2.1 i.succ)
  let s (j : R) := qScale q (additiveDegree (sel j))
  have hr (j : R) : r j ≠ 0 := div_ne_zero (by exact_mod_cast hD.ne') (qScale_ne_zero hq0 _)
  have hs (j : R) : s j ≠ 0 := qScale_ne_zero hq0 _
  have hrp := Finset.prod_ne_zero_iff.mpr (fun j (_ : j ∈ Finset.univ) => hr j)
  have hsp := Finset.prod_ne_zero_iff.mpr (fun j (_ : j ∈ Finset.univ) => hs j)
  have he := congrArg (fun z : ℂ => Real.log ‖z‖) (map_minor_det d S H p q hq sel)
  change Real.log ‖((clearedMinor d S H p q sel).det : ℂ)‖ =
    Real.log ‖(∏ j, r j) * (∏ j, s j) * (minor d p q S H sel).det‖ at he
  rw [norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (mul_ne_zero hrp hsp)) (norm_ne_zero_iff.mpr hdet),
    norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hrp) (norm_ne_zero_iff.mpr hsp),
    norm_prod, norm_prod,
    Real.log_prod (fun j _ => norm_ne_zero_iff.mpr (hr j)),
    Real.log_prod (fun j _ => norm_ne_zero_iff.mpr (hs j))] at he
  have hrlog (j : R) : Real.log ‖r j‖ =
      Real.log D - ∑ i, (j.2.1 i.succ : ℝ) * Real.log (modulus (q i)) := by
    unfold r
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD,
      Real.log_div hD.ne' (norm_ne_zero_iff.mpr (qScale_ne_zero hq0 _)), log_qScale hq0]
  simp only [hrlog, s, log_qScale hq0, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at he
  let rowCost (j : R) := ∑ i, (j.2.1 i.succ : ℝ) * Real.log (modulus (q i))
  let columnCost (j : R) := ∑ i, (additiveDegree (sel j) i : ℝ) * Real.log (modulus (q i))
  change _ = M * Real.log D - (∑ j, rowCost j) + (∑ j, columnCost j) + _ at he
  have hDlog := mul_le_mul_of_nonneg_left
    (log_denominator_le F d.B.v0 H (one_div_nonneg.mpr hθ.le) hv hH
      (fun i => ceil_log_weight_pos (hQ i))) hM.le
  have hcols : (∑ j, columnCost j) ≤ M * H := by
    calc
      _ ≤ ∑ _j : R, H := Finset.sum_le_sum fun j _ => by
        apply le_trans _ (source_additive_weight_le d Q H hQ (sel j))
        apply Finset.sum_le_sum
        intro i _
        rw [mul_comm (logWeights Q i)]
        exact mul_le_mul_of_nonneg_left (log_le_weight q i (hq i)) (Nat.cast_nonneg _)
      _ = _ := by
        change (∑ _j : R, H) = (Fintype.card R : ℝ) * H
        simp
  have hrow (j : R) :
      weight (logWeights Q) (fun i => j.2.1 i.succ) - 2 * (H * (d.B.theta : ℝ) / wmin) ≤
      rowCost j := by
    have hA : (∑ i : Fin d.B.m, (j.2.1 i.succ : ℝ)) ≤ H * (d.B.theta : ℝ) / wmin := by
      apply (le_div_iff₀ hwmin).mpr
      rw [Finset.sum_mul]
      exact (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hw i) (Nat.cast_nonneg _)).trans
        (row_weighted_cost_le hv hθ (fun i => ceil_log_weight_pos (hQ i)) j)
    have hB : (∑ i, (j.2.1 i.succ : ℝ) * (logWeights Q i - 2)) ≤ rowCost j := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have := weight_lt_log_add_two q i (hq i)
      linarith
    calc
      _ ≤ weight (logWeights Q) (fun i => j.2.1 i.succ) - 2 * ∑ i : Fin d.B.m, (j.2.1 i.succ : ℝ) := by linarith
      _ = _ := by
        unfold weight
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ _ := hB
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) => hrow j)
  have hmean : (∑ j : R, weight (logWeights Q) (fun i => j.2.1 i.succ)) = M * H * mean d Q H := by
    change _ = (Fintype.card R : ℝ) * H * mean d Q H
    simpa only [weight, rowBeta, LemniscateTranslatedDeterminant.indexWeight,
      MatrixTranslationBounds.weight, InterpolationMatrix.exponentVector_apply, mul_comm] using
      row_weight_sum_eq_mean d Q H hQ hH
  simp only [Finset.sum_sub_distrib, hmean, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at ht
  change M * H * mean d Q H - M * (2 * (H * (d.B.theta : ℝ) / wmin)) ≤ _ at ht
  apply (le_div_iff₀ hMH).mpr
  rw [he] at hgain
  unfold arithmeticError
  change (-1 + mean d Q H + gain -
    ((Arithmetic.lcmConstant * (1 / (d.B.theta : ℝ)) * (d.B.m : ℝ)) / (d.B.v0 : ℝ) +
      Arithmetic.lcmConstant * ∑ i, 1 / logWeights Q i +
      (d.B.theta : ℝ) / wmin + (d.B.theta : ℝ) / wmin)) * (M * H) ≤ _
  change M * Real.log D ≤
    M * (H * (Arithmetic.lcmConstant * (1 / (d.B.theta : ℝ)) * (d.B.m : ℝ) / (d.B.v0 : ℝ) +
      Arithmetic.lcmConstant * ∑ i, 1 / logWeights Q i)) at hDlog
  change gain * (M * H) ≤ _ at hgain
  calc
    _ = gain * (M * H) - M * (H * (Arithmetic.lcmConstant * (1 / (d.B.theta : ℝ)) *
        (d.B.m : ℝ) / (d.B.v0 : ℝ) + Arithmetic.lcmConstant * ∑ i, 1 / logWeights Q i)) -
        M * H + (M * H * mean d Q H - M * (2 * (H * (d.B.theta : ℝ) / wmin))) := by ring
    _ ≤ gain * (M * H) - M * Real.log D - (∑ j, columnCost j) + ∑ j, rowCost j :=
      add_le_add (sub_le_sub (sub_le_sub_left hDlog _) hcols) ht
    _ ≤ _ := by linarith only [hgain]

theorem denominator_lower {ν cost : ℝ} (d : ScalarData ν cost) (p q c : Fin d.B.m → GaussianInt)
    (base : GaussianInt) (hb : 1 < modulus base) (n : Fin d.B.m → ℕ)
    (hqn : ∀ i, q i = c i * base ^ n i) (hq : ∀ i, 2 ≤ modulus (q i))
    (u wmin H : ℝ) (hu : 0 ≤ u) (hmin : 0 < wmin) (hH : 0 < H)
    (hwmin : ∀ i, wmin ≤ logWeights (weightProxy q) i)
    (hn : ∀ i, u * Real.log (modulus (q i)) ≤ (n i : ℝ) * Real.log (modulus base))
    (hcard : (Fintype.card {t : Label d.N (d.B.w0 : ℝ) (logWeights (weightProxy q)) H //
      weight (logWeights (weightProxy q)) (additiveDegree t.2) ≤ (d.P.A : ℝ) * H} : ℝ) ≤
        d.P.eta * rowCount d (weightProxy q) H)
    (S : ℕ) (sel : Row d (weightProxy q) H → Column d (weightProxy q) H)
    (hdet : (minor d p q S H sel).det ≠ 0) :
    -1 + mean d (weightProxy q) H +
      (u * ((d.P.A : ℝ) * (1 - d.P.eta) - mean d (weightProxy q) H) - 2 * u / wmin) -
      (arithmeticError d (weightProxy q) wmin + (d.B.theta : ℝ) / wmin) ≤
        Real.log ‖(minor d p q S H sel).det‖ / (rowCount d (weightProxy q) H * H) := by
  classical
  let Q := weightProxy q
  let M := rowCount d Q H
  let g := u * ((d.P.A : ℝ) * (1 - d.P.eta) - mean d Q H) - 2 * u / wmin
  let L := ⌈M * H * g / Real.log (modulus base)⌉₊
  have hQ := weightProxy_two_le hq
  have hw0 : 0 < (d.B.w0 : ℝ) := by exact_mod_cast d.B.w0_pos
  have hround (i : Fin d.B.m) : u * (logWeights Q i - 2) ≤ (n i : ℝ) * Real.log (modulus base) :=
    (mul_le_mul_of_nonneg_left (by have := weight_lt_log_add_two q i (hq i); linarith) hu).trans (hn i)
  have hdiv : base ^ L ∣ (clearedMinor d S H p q sel).det := by
    apply denominator_power_dvd d S H p q c hq base n hqn sel L
    apply weighted_assignment_exponent d Q hQ hH hmin hwmin
      (fun t : Label d.N (d.B.w0 : ℝ) (logWeights Q) H => additiveDegree t.2)
      (fun t => (le_add_of_nonneg_left (by positivity)).trans
        (source_weight_le hw0 (fun i => ceil_log_weight_pos (hQ i)) t.2))
      hcard base hb u hu n hround
  obtain ⟨z, hz⟩ := hdiv
  have hz0 : z ≠ 0 := by
    intro he
    exact cleared_det_ne_zero d S H p q hq sel hdet (by rw [hz, he, mul_zero])
  apply lower_of_cleared_norm d p q hq wmin H hmin hH hwmin S sel hdet g
  have hb0 : 0 < modulus base := zero_lt_one.trans hb
  have hcz : ((clearedMinor d S H p q sel).det : ℂ) = (base : ℂ) ^ L * (z : ℂ) := by
    simpa only [GaussianInt.toComplex_mul, GaussianInt.toComplex.map_pow] using
      congrArg (fun x : GaussianInt => (x : ℂ)) hz
  rw [hcz, norm_mul, norm_pow, Real.log_mul (pow_pos hb0 _).ne'
    (norm_ne_zero_iff.mpr (GaussianInt.toComplex_eq_zero.not.mpr hz0)), Real.log_pow]
  have hL := (div_le_iff₀ (Real.log_pos hb)).mp (Nat.le_ceil (M * H * g / Real.log (modulus base)))
  have hzlog := Real.log_nonneg (modulus_one_le hz0)
  change g * (M * H) ≤ _
  linarith

end LemniscateDyadic.GaussianProof
