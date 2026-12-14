import LemniscateDyadic.Minor
import QuadraticPi.LemniscateAnalyticRowData
import LemniscateDyadic.FinitePrimes

noncomputable section

namespace LemniscateDyadic

open QuadraticPi OAI.PiExponent
open LemniscateDeterminant MatrixArithmetic FinitePrimes
open scoped BigOperators

private theorem base_log_lower (base : ℕ) (hb : 2 ≤ base) (δ : ℝ) (hδ : δ ≤ 1) (q c n : ℕ)
    (hc : 1 ≤ c) (hqn : q = c * base ^ n) (hco : (c : ℝ) ≤ (q : ℝ) ^ δ) :
    (1 - δ) * (logWeights (fun _ : Fin 1 => q) 0 - 1) ≤ (n : ℝ) * Real.log (base : ℝ) := by
  have hcR : 0 < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hbR : 0 < (base : ℝ) := by exact_mod_cast (by omega : 0 < base)
  have hqR : 0 < (q : ℝ) := by
    rw [hqn, Nat.cast_mul, Nat.cast_pow]
    exact mul_pos hcR (pow_pos hbR _)
  have hlog := Real.log_le_log hcR hco
  rw [Real.log_rpow hqR] at hlog
  have he : Real.log (q : ℝ) = Real.log (c : ℝ) + (n : ℝ) * Real.log (base : ℝ) := by
    rw [hqn, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul hcR.ne' (pow_pos hbR _).ne', Real.log_pow]
  have hw : logWeights (fun _ : Fin 1 => q) 0 - 1 ≤ Real.log (q : ℝ) := by
    have := (Nat.ceil_lt_add_one (Real.log_natCast_nonneg q)).le
    unfold logWeights
    linarith
  exact (mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hδ)).trans (by linarith)

private theorem sum_exponent_lower {m : ℕ} {w : Fin m → ℝ} {H wmin U : ℝ}
    (base : ℕ) (n β τ : Fin m → ℕ) (hβτ : ∀ i, β i ≤ τ i)
    (hmin : 0 < wmin) (hwmin : ∀ i, wmin ≤ w i) (hU : 0 ≤ U)
    (hτ : weight w τ ≤ H) (hn : ∀ i, U * (w i - 1) ≤ (n i : ℝ) * Real.log (base : ℝ)) :
    U * (weight w τ - weight w β) - U * H / wmin ≤
      (exponent n β τ : ℝ) * Real.log (base : ℝ) := by
  have hone : (∑ i, ((τ i - β i : ℕ) : ℝ)) ≤ H / wmin := by
    apply (le_div_iff₀ hmin).2
    rw [mul_comm, Finset.mul_sum]
    apply le_trans _ hτ
    apply Finset.sum_le_sum
    intro i _
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le (τ i) (β i)) hmin.le).trans
      (mul_le_mul_of_nonneg_right (hwmin i) (Nat.cast_nonneg _))
  calc
    _ ≤ U * (weight w τ - weight w β) - U * ∑ i, ((τ i - β i : ℕ) : ℝ) := by
      rw [mul_div_assoc]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left hone hU) _
    _ = ∑ i, U * (w i - 1) * ((τ i - β i : ℕ) : ℝ) := by
      simp only [weight, ← Finset.sum_sub_distrib, Finset.mul_sum, Nat.cast_sub (hβτ _)]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i, (n i : ℝ) * Real.log (base : ℝ) * ((τ i - β i : ℕ) : ℝ) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hn i) (Nat.cast_nonneg _)
    _ = _ := by
      simp only [exponent, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem selected_minor_base_lower {m N S : ℕ} {w0 v0 theta F H wmin δ A η : ℝ}
    (base : ℕ) (hb : 2 ≤ base) (p : Fin m → ℤ) (q c n : Fin m → ℕ)
    (hq : ∀ i, 2 ≤ q i) (hc : ∀ i, 1 ≤ c i)
    (hqn : ∀ i, q i = c i * base ^ n i) (hco : ∀ i, (c i : ℝ) ≤ (q i : ℝ) ^ δ)
    (hδ : δ ≤ 1) (hN : 0 < N) (hw0 : 0 < w0) (hv0 : 0 < v0)
    (htheta : 0 < theta) (hF : 0 ≤ F) (hH : 0 < H) (hA : 0 ≤ A)
    (hmin : 0 < wmin) (hwmin : ∀ i, wmin ≤ logWeights q i)
    (hcard : (Fintype.card {t : Label N w0 (logWeights q) H //
        weight (logWeights q) (additiveDegree t.2) ≤ A * H} : ℝ) ≤
      η * (Fintype.card (LemniscateDeterminant.Row N v0 theta (logWeights q) H) : ℝ))
    (selection : LemniscateDeterminant.Row N v0 theta (logWeights q) H →
      LemniscateDeterminant.Column w0 (logWeights q) H)
    (hdet : (selectedMinor N S w0 v0 theta F H p q selection).det ≠ 0) :
    -1 + (1 - δ) * (A * (1 - η)) + δ * meanRowWeight (N ^ 2) v0 theta q H -
      (Arithmetic.lcmConstant * F * m / v0 +
        Arithmetic.lcmConstant * ∑ i, 1 / logWeights q i + (theta + (1 - δ)) / wmin) ≤
      Real.log ‖(selectedMinor N S w0 v0 theta F H p q selection).det‖ /
        ((Fintype.card (LemniscateDeterminant.Row N v0 theta (logWeights q) H) : ℝ) * H) := by
  classical
  let R := LemniscateDeterminant.Row N v0 theta (logWeights q) H
  let J := Label N w0 (logWeights q) H
  let M : ℝ := Fintype.card R
  let U := 1 - δ
  let μ := meanRowWeight (N ^ 2) v0 theta q H
  let W := weight (logWeights q)
  let D := denominator q (truncationOrders q F v0) H
  let mat := selectedMinor N S w0 v0 theta F H p q selection
  let B := M * H * (U * (A * (1 - η) - μ) - U / wmin)
  let L : ℕ := ⌈B / Real.log (base : ℝ)⌉₊
  have hw : ∀ i, 0 < logWeights q i := fun i => ceil_log_weight_pos (hq i)
  have hq0 : ∀ i, 0 < q i := fun i => by have := hq i; omega
  have hbR : 1 < (base : ℝ) := by exact_mod_cast (by omega : 1 < base)
  have hlogBase : 0 < Real.log (base : ℝ) := Real.log_pos hbR
  have hU : 0 ≤ U := sub_nonneg.mpr hδ
  have hM : 0 < M := by
    change 0 < (Fintype.card R : ℝ)
    exact_mod_cast actual_row_card_pos (pow_pos hN 2) hv0 htheta hH hw
  have hMH := mul_pos hM hH
  have hWb : (∑ r : R, W (fun i => r.2.1 i.succ)) = M * H * μ := by
    simp only [μ, meanRowWeight, rowWeightedSum, M, R, W, weight, mul_div_cancel₀ _ hMH.ne']
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hL : ∀ g : R → J, Function.Injective g →
      (∀ r i, r.2.1 i.succ ≤ additiveDegree (g r).2 i) →
      L ≤ ∑ r, exponent n (fun i => r.2.1 i.succ) (additiveDegree (g r).2) := by
    intro g hg hsup
    have hsum := assignment_weight_lower g hg (fun t => W (additiveDegree t.2))
      (fun _ => Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _))
      (mul_nonneg hA hH.le) hcard
    have hrow (r : R) : U * (W (additiveDegree (g r).2) -
        W (fun i => r.2.1 i.succ)) - U * H / wmin ≤
        (exponent n (fun i => r.2.1 i.succ) (additiveDegree (g r).2) : ℝ) * Real.log (base : ℝ) := by
      apply sum_exponent_lower base n _ _ (hsup r) hmin hwmin hU
      · have hs := source_weight_le hw0 hw (g r).2
        exact (le_add_of_nonneg_left (by positivity)).trans hs
      · intro i
        exact base_log_lower base hb δ hδ (q i) (c i) (n i) (hc i) (hqn i) (hco i)
    have hh := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) => hrow r)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hWb] at hh
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hlogBase).2
    push_cast
    change (1 - η) * M * (A * H) ≤ ∑ r : R, W (additiveDegree (g r).2) at hsum
    change U * ((∑ r : R, W (additiveDegree (g r).2)) - M * H * μ) -
      M * (U * H / wmin) ≤ _ at hh
    calc
      B = U * ((1 - η) * M * (A * H) - M * H * μ) - M * (U * H / wmin) := by
        dsimp only [B]
        ring
      _ ≤ _ := (sub_le_sub_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hsum _) hU) _).trans hh
  obtain ⟨z, hz, hzEq⟩ := selected_minor_power (S := S) (F := F) base p q c n hq hqn hw0 selection L hL
  have hD := denominator_pos q (truncationOrders q F v0) H
  let r (i : R) : ℝ := D * rowScale q (fun j => i.2.1 j.succ)
  let s (i : R) : ℝ := columnScale q (additiveDegree (selection i))
  have hr (i : R) : 0 < r i := mul_pos hD (rowScale_pos hq0 _)
  have hs (i : R) : 0 < s i := columnScale_pos hq0 _
  have hrp : 0 < ∏ i : R, r i := Finset.prod_pos (fun i _ => hr i)
  have hsp : 0 < ∏ i : R, s i := Finset.prod_pos (fun i _ => hs i)
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, mul_zero] at hzEq
    have hrC : (((∏ i : R, r i) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hrp.ne'
    have hsC : (((∏ i : R, s i) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsp.ne'
    exact (mul_ne_zero (mul_ne_zero hrC hsC) hdet) hzEq
  have hn := Real.log_nonneg (one_le_norm_of_mem_quadraticOrder 1 hz hz0)
  have he := congrArg (fun z : ℂ => Real.log ‖z‖) hzEq
  change Real.log ‖(((∏ i : R, r i) : ℝ) : ℂ) * (((∏ i : R, s i) : ℝ) : ℂ) * mat.det‖ =
    Real.log ‖(base : ℂ) ^ L * z‖ at he
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrp,
    abs_of_pos hsp, Complex.norm_natCast] at he
  rw [Real.log_mul (mul_pos hrp hsp).ne' (norm_pos_iff.mpr hdet).ne',
    Real.log_mul hrp.ne' hsp.ne',
    Real.log_mul (pow_pos (zero_lt_one.trans hbR) L).ne' (norm_pos_iff.mpr hz0).ne',
    Real.log_pow, Real.log_prod (fun i _ => (hr i).ne'), Real.log_prod (fun i _ => (hs i).ne')] at he
  have hrlog (i : R) : Real.log (r i) =
      Real.log D - ∑ j, (i.2.1 j.succ : ℝ) * Real.log (q j : ℝ) := by
    dsimp only [r]
    rw [Real.log_mul hD.ne' (rowScale_pos hq0 _).ne', log_rowScale hq0, sub_eq_add_neg]
  simp only [hrlog, s, log_columnScale hq0, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at he
  change M * Real.log D - rowCost (N ^ 2) v0 theta q H + columnCost q selection +
    Real.log ‖mat.det‖ = (L : ℝ) * Real.log (base : ℝ) + Real.log ‖z‖ at he
  have hDlog := mul_le_mul_of_nonneg_left (log_denominator_le F v0 H hF hv0 hH hw) hM.le
  have hcols := selected_column_log_cost_le q hq hw0 selection
  have hrows := all_row_log_cost_lower (K := N ^ 2) (H := H) q hq hv0 htheta hmin hwmin
  have hrows' : M * H * μ - M * H * theta / wmin ≤ rowCost (N ^ 2) v0 theta q H := by
    unfold μ meanRowWeight
    rw [mul_div_cancel₀ _ hMH.ne']
    exact hrows
  have hceil : B ≤ (L : ℝ) * Real.log (base : ℝ) :=
    (div_le_iff₀ hlogBase).mp (Nat.le_ceil (B / Real.log (base : ℝ)))
  change M * Real.log D ≤ _ at hDlog
  change _ ≤ M * H at hcols
  apply (le_div_iff₀ hMH).2
  change (-1 + U * (A * (1 - η)) + δ * μ -
    (Arithmetic.lcmConstant * F * (m : ℝ) / v0 +
      Arithmetic.lcmConstant * ∑ i, 1 / logWeights q i + (theta + U) / wmin)) * (M * H) ≤
        Real.log ‖mat.det‖
  dsimp only [B] at hceil
  have hδU : δ = 1 - U := by dsimp [U]; ring
  rw [hδU]
  calc
    _ = M * H * (U * (A * (1 - η) - μ) - U / wmin) -
        M * (H * (Arithmetic.lcmConstant * F * (m : ℝ) / v0 +
          Arithmetic.lcmConstant * ∑ i, 1 / logWeights q i)) -
        M * H + (M * H * μ - M * H * theta / wmin) := by ring
    _ ≤ (L : ℝ) * Real.log (base : ℝ) - M * Real.log D -
        columnCost q selection + rowCost (N ^ 2) v0 theta q H :=
      add_le_add (sub_le_sub (sub_le_sub hceil hDlog) hcols) hrows'
    _ ≤ Real.log ‖mat.det‖ := by linarith only [he, hn]

open LemniscateDataConstruction LemniscateExponentConditional in
private theorem weighted_assignment_exponent {ν cost : ℝ} (d : ScalarData ν cost)
    (q : Fin d.B.m → ℕ) (hq : ∀ i, 2 ≤ q i) {H wmin : ℝ}
    (hH : 0 < H) (hmin : 0 < wmin) (hwmin : ∀ i, wmin ≤ logWeights q i)
    {J : Type} [Fintype J] (τ : J → Fin d.B.m → ℕ)
    (hτ : ∀ t, weight (logWeights q) (τ t) ≤ H)
    (hcard : (Fintype.card {t : J // weight (logWeights q) (τ t) ≤ (d.P.A : ℝ) * H} : ℝ) ≤
      d.P.eta * rowCount d q H)
    (base : ℕ) (hb : Nat.Prime base) (u : ℝ) (hu : 0 ≤ u) (n : Fin d.B.m → ℕ)
    (hn : ∀ i, u * (logWeights q i - 1) ≤ (n i : ℝ) * Real.log (base : ℝ))
    (g : Row d q H → J) (hg : Function.Injective g)
    (hsup : ∀ r i, r.2.1 i.succ ≤ τ (g r) i) :
    ⌈rowCount d q H * H * (u * ((d.P.A : ℝ) * (1 - d.P.eta) - mean d q H) -
        u / wmin) / Real.log (base : ℝ)⌉₊ ≤
      ∑ r, exponent n (fun i => r.2.1 i.succ) (τ (g r)) := by
  have hw (i : Fin d.B.m) : 0 < logWeights q i := ceil_log_weight_pos (hq i)
  have hlog : 0 < Real.log (base : ℝ) := Real.log_pos (by exact_mod_cast hb.one_lt)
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
    rowCount d q H * H * mean d q H) - rowCount d q H * (u * H / wmin) ≤ _ at hh
  calc
    _ = u * ((1 - d.P.eta) * rowCount d q H * ((d.P.A : ℝ) * H) -
          rowCount d q H * H * mean d q H) - rowCount d q H * (u * H / wmin) := by ring
    _ ≤ _ := (sub_le_sub_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hsum _) hu) _).trans hh

set_option maxHeartbeats 500000 in
open LemniscateDataConstruction LemniscateExponentConditional in
theorem selected_minor_twosided_lower {ν cost : ℝ} (d : ScalarData ν cost)
    (Pq Pp : Finset ℕ) (a : ℕ → ℝ) (hdisj : Disjoint Pq Pp)
    (hprime : ∀ b ∈ Pq ∪ Pp, Nat.Prime b) (ha : ∀ b ∈ Pq ∪ Pp, 0 ≤ a b)
    (p : Fin d.B.m → ℤ) (q : Fin d.B.m → ℕ) (hq : ∀ i, 2 ≤ q i)
    (haq : ∀ b ∈ Pq, ∀ i, a b * Real.log (q i : ℝ) ≤ valuationWeight b (q i))
    (hap : ∀ b ∈ Pp, ∀ i, a b * Real.log (q i : ℝ) ≤ valuationWeight b (p i).natAbs)
    (wmin H : ℝ) (hmin : 0 < wmin) (hH : 0 < H) (hwmin : ∀ i, wmin ≤ logWeights q i)
    (hcardq : (Fintype.card {t : Label d.N (d.B.w0 : ℝ) (logWeights q) H //
      weight (logWeights q) (additiveDegree t.2) ≤ (d.P.A : ℝ) * H} : ℝ) ≤
        d.P.eta * rowCount d q H)
    (hcardp : (Fintype.card {t : NumeratorLabel (d.B.v0 : ℝ) (logWeights q) H //
      weight (logWeights q) t.2 ≤ (d.P.A : ℝ) * H} : ℝ) ≤ d.P.eta * rowCount d q H)
    (S : ℕ) (selection : Row d q H → Column d q H)
    (hdet : (minor d p q S H selection).det ≠ 0) :
    -1 + mean d q H + ((∑ b ∈ Pq, a b) + ∑ b ∈ Pp, a b) *
      ((d.P.A : ℝ) * (1 - d.P.eta) - mean d q H) -
      (arithmeticError d q wmin + (∑ b ∈ Pq, a b) / wmin + (∑ b ∈ Pp, a b) / wmin) ≤
      Real.log ‖(minor d p q S H selection).det‖ / (rowCount d q H * H) := by
  classical
  let R := Row d q H
  let M := rowCount d q H
  let μ := mean d q H
  let x := (d.P.A : ℝ) * (1 - d.P.eta)
  let F := 1 / (d.B.theta : ℝ)
  let D := denominator q (truncationOrders q F (d.B.v0 : ℝ)) H
  let B (b : ℕ) := M * H * (a b * (x - μ) - a b / wmin)
  let L (b : ℕ) := ⌈B b / Real.log (b : ℝ)⌉₊
  have hθ : 0 < (d.B.theta : ℝ) := by exact_mod_cast d.B.theta_pos
  have hv : 0 < (d.B.v0 : ℝ) := by exact_mod_cast d.B.v0_pos
  have hw0 : 0 < (d.B.w0 : ℝ) := by exact_mod_cast d.B.w0_pos
  have hw (i : Fin d.B.m) : 0 < logWeights q i := ceil_log_weight_pos (hq i)
  have hq0 (i : Fin d.B.m) : 0 < q i := by have := hq i; omega
  have hround (b : ℕ) (hb : b ∈ Pq ∪ Pp) (u : Fin d.B.m → ℕ)
      (hu : ∀ i, a b * Real.log (q i : ℝ) ≤ valuationWeight b (u i)) :
      ∀ i, a b * (logWeights q i - 1) ≤ (u i).factorization b * Real.log (b : ℝ) := by
    intro i
    have hbnd := (Nat.ceil_lt_add_one (Real.log_natCast_nonneg (q i))).le
    have hceil : logWeights q i - 1 ≤ Real.log (q i : ℝ) := by
      change (⌈Real.log (q i : ℝ)⌉₊ : ℝ) - 1 ≤ _
      linarith
    exact (mul_le_mul_of_nonneg_left hceil (ha b hb)).trans (hu i)
  have hdiv (b : ℕ) (hb : b ∈ Pq ∪ Pp) :
      (b : Gaussian) ^ L b ∣ (clearedMinor S F H p selection).det := by
    have hb' := hprime b hb
    rcases Finset.mem_union.mp hb with hbq | hbp
    · have hqd (i : Fin d.B.m) := Nat.ordProj_dvd (q i) b
      choose c hc using hqd
      have hc' (i : Fin d.B.m) : q i = c i * b ^ (q i).factorization b := by simpa [mul_comm] using hc i
      apply cleared_minor_denominator_power b p q c (fun i => (q i).factorization b)
        hq hc' hw0 selection (L b)
      exact weighted_assignment_exponent d q hq hH hmin hwmin (fun t : Label d.N
        (d.B.w0 : ℝ) (logWeights q) H => additiveDegree t.2)
        (fun t => (le_add_of_nonneg_left (by positivity)).trans (source_weight_le hw0 hw t.2))
        hcardq b hb' (a b) (ha b hb) _ (hround b hb q (haq b hbq))
    · have hpd (i : Fin d.B.m) : (b : ℤ) ^ (p i).natAbs.factorization b ∣ p i := by
        exact_mod_cast (Int.natCast_dvd.mpr (Nat.ordProj_dvd (p i).natAbs b))
      choose c hc using hpd
      have hc' (i : Fin d.B.m) : p i = c i * (b : ℤ) ^ (p i).natAbs.factorization b := by
        simpa [mul_comm] using hc i
      apply cleared_minor_numerator_power b p c q (fun i => (p i).natAbs.factorization b)
        hq hc' hw0 hv hθ selection (L b)
      exact weighted_assignment_exponent d q hq hH hmin hwmin
        (fun t : NumeratorLabel (d.B.v0 : ℝ) (logWeights q) H => t.2.val)
        (fun t => (mem_realWeightedSimplex hw).1 t.2.property)
        hcardp b hb' (a b) (ha b hb) _ (hround b hb (fun i => (p i).natAbs) (hap b hbp))
  obtain ⟨z, hz⟩ := rational_prime_power_product_dvd (Pq ∪ Pp) L
    (clearedMinor S F H p selection).det hprime hdiv
  let r (i : R) : ℝ := D * rowScale q (fun j => i.2.1 j.succ)
  let s (i : R) : ℝ := columnScale q (additiveDegree (selection i))
  let P := Pq ∪ Pp
  have hD : 0 < D := denominator_pos q _ H
  have hr (i : R) : 0 < r i := mul_pos hD (rowScale_pos hq0 _)
  have hs (i : R) : 0 < s i := columnScale_pos hq0 _
  have hrp : 0 < ∏ i : R, r i := Finset.prod_pos (fun i _ => hr i)
  have hsp : 0 < ∏ i : R, s i := Finset.prod_pos (fun i _ => hs i)
  have hbpos (b : ℕ) (hb : b ∈ P) : (0 : ℝ) < b := by exact_mod_cast (hprime b hb).pos
  have hBpos : 0 < ∏ b ∈ P, (b : ℝ) ^ L b :=
    Finset.prod_pos fun b hb => pow_pos (hbpos b hb) _
  have hzEq := congrArg gaussianCast hz
  simp only [map_mul, map_prod, map_pow, map_natCast,
    map_clearedMinor_det p q hq hw0 selection] at hzEq
  change (((∏ i : R, r i) : ℝ) : ℂ) * (((∏ i : R, s i) : ℝ) : ℂ) *
    (minor d p q S H selection).det = (∏ b ∈ P, (b : ℂ) ^ L b) * (z : ℂ) at hzEq
  have hz0 : (z : ℂ) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hzEq
    exact (mul_ne_zero (mul_ne_zero (by exact_mod_cast hrp.ne') (by exact_mod_cast hsp.ne'))
      hdet) hzEq
  have hn := Real.log_nonneg (one_le_norm_of_mem_quadraticOrder 1 z.property hz0)
  have he := congrArg (fun z : ℂ => Real.log ‖z‖) hzEq
  simp only [norm_mul, norm_pow, norm_prod, Complex.norm_real, Real.norm_eq_abs,
    (fun i => abs_of_pos (hr i)), (fun i => abs_of_pos (hs i)), Complex.norm_natCast] at he
  rw [Real.log_mul (mul_pos hrp hsp).ne' (norm_pos_iff.mpr hdet).ne',
    Real.log_mul hrp.ne' hsp.ne', Real.log_mul hBpos.ne' (norm_pos_iff.mpr hz0).ne',
    Real.log_prod (fun b hb => (pow_pos (hbpos b hb) (L b)).ne'),
    Real.log_prod (fun i _ => (hr i).ne'), Real.log_prod (fun i _ => (hs i).ne')] at he
  have hrlog (i : R) : Real.log (r i) = Real.log D -
      ∑ j, (i.2.1 j.succ : ℝ) * Real.log (q j : ℝ) := by
    dsimp only [r]
    rw [Real.log_mul hD.ne' (rowScale_pos hq0 _).ne', log_rowScale hq0, sub_eq_add_neg]
  simp only [hrlog, s, log_columnScale hq0, Real.log_pow, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
  change M * Real.log D - rowCost (d.N ^ 2) (d.B.v0 : ℝ) (d.B.theta : ℝ) q H +
    LemniscateDeterminant.columnCost (N := d.N) (v0 := (d.B.v0 : ℝ))
      (theta := (d.B.theta : ℝ)) q selection + Real.log ‖(minor d p q S H selection).det‖ =
      (∑ b ∈ P, (L b : ℝ) * Real.log (b : ℝ)) + Real.log ‖(z : ℂ)‖ at he
  have hM : 0 < M := by
    change 0 < (Fintype.card (Row d q H) : ℝ)
    exact_mod_cast LemniscateAnalyticRowData.row_card_pos d q H hq hH
  have hMH := mul_pos hM hH
  have hDlog := mul_le_mul_of_nonneg_left
    (log_denominator_le F (d.B.v0 : ℝ) H (one_div_nonneg.mpr hθ.le) hv hH hw) hM.le
  have hcols : LemniscateDeterminant.columnCost (N := d.N) (v0 := (d.B.v0 : ℝ))
      (theta := (d.B.theta : ℝ)) q selection ≤ M * H :=
    LemniscateDeterminant.selected_column_log_cost_le (N := d.N) (v0 := (d.B.v0 : ℝ))
      (theta := (d.B.theta : ℝ)) q hq hw0 selection
  have hrows := all_row_log_cost_lower (K := d.N ^ 2) (H := H) q hq hv hθ hmin hwmin
  have hrows' : M * H * μ - M * H * (d.B.theta : ℝ) / wmin ≤
      rowCost (d.N ^ 2) (d.B.v0 : ℝ) (d.B.theta : ℝ) q H := by
    have hμ : μ = rowWeightedSum (d.N ^ 2) (d.B.v0 : ℝ) (d.B.theta : ℝ) q H / (M * H) := by
      simp only [μ, mean, d.square, meanRowWeight]
      rfl
    rw [hμ, mul_div_cancel₀ _ hMH.ne']
    exact hrows
  have hceil : (∑ b ∈ P, B b) ≤ ∑ b ∈ P, (L b : ℝ) * Real.log (b : ℝ) := by
    apply Finset.sum_le_sum
    intro b hb
    have hlog : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (hprime b hb).one_lt)
    exact (div_le_iff₀ hlog).mp (Nat.le_ceil (B b / Real.log (b : ℝ)))
  have hsumB (P' : Finset ℕ) : (∑ b ∈ P', B b) =
      M * H * ((∑ b ∈ P', a b) * (x - μ) - (∑ b ∈ P', a b) / wmin) := by
    simp only [B, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_div]
  rw [Finset.sum_union hdisj, hsumB, hsumB] at hceil
  apply (le_div_iff₀ hMH).2
  change (-1 + μ + ((∑ b ∈ Pq, a b) + ∑ b ∈ Pp, a b) * (x - μ) -
    (arithmeticError d q wmin + (∑ b ∈ Pq, a b) / wmin + (∑ b ∈ Pp, a b) / wmin)) *
      (M * H) ≤ _
  calc
    _ = M * H * ((∑ b ∈ Pq, a b) * (x - μ) - (∑ b ∈ Pq, a b) / wmin) +
          M * H * ((∑ b ∈ Pp, a b) * (x - μ) - (∑ b ∈ Pp, a b) / wmin) -
        M * (H * (Arithmetic.lcmConstant * F * (d.B.m : ℝ) / (d.B.v0 : ℝ) +
          Arithmetic.lcmConstant * ∑ i, 1 / logWeights q i)) -
        M * H + (M * H * μ - M * H * (d.B.theta : ℝ) / wmin) := by
      unfold arithmeticError
      dsimp only [F]
      ring
    _ ≤ (∑ b ∈ P, (L b : ℝ) * Real.log (b : ℝ)) - M * Real.log D -
        LemniscateDeterminant.columnCost (N := d.N) (v0 := (d.B.v0 : ℝ))
      (theta := (d.B.theta : ℝ)) q selection + rowCost (d.N ^ 2) (d.B.v0 : ℝ) (d.B.theta : ℝ) q H := by
      apply add_le_add (sub_le_sub (sub_le_sub _ hDlog) hcols) hrows'
      exact hceil
    _ ≤ Real.log ‖(minor d p q S H selection).det‖ := by linarith only [he, hn]

end LemniscateDyadic
