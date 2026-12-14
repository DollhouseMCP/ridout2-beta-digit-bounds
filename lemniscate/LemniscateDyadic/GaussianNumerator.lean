import LemniscateDyadic.GaussianMinor

noncomputable section

namespace LemniscateDyadic.GaussianProof

open QuadraticPi OAI.PiExponent
open LemniscateDataConstruction LemniscateExponentConditional
open LemniscateAnalyticRowData LemniscateDeterminant MatrixArithmetic
open scoped BigOperators

local macro "entryNumeratorBinomial" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LemniscateDyadic.Entry `LemniscateDyadic.numerator_binomial))

private def numeratorRowCoeff {m : ℕ} (lambda : GaussianInt) (p : Fin m → GaussianInt)
    (β δ : Fin m → ℕ) : GaussianInt :=
  ∏ i, ((δ i).choose (β i) : GaussianInt) * (lambda * p i) ^ (δ i - β i)

private theorem numeratorRowCoeff_eq_zero {m : ℕ} (lambda : GaussianInt) (p : Fin m → GaussianInt)
    (β δ : Fin m → ℕ) (h : ¬ ∀ i, β i ≤ δ i) : numeratorRowCoeff lambda p β δ = 0 := by
  push Not at h
  obtain ⟨i, hi⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.choose_eq_zero_of_lt hi])

open Polynomial in
private def numeratorColumnCoeff {m : ℕ} (d : ClearingData m) (q : Fin m → GaussianInt)
    (k a b : ℕ) (δ α : Fin m → ℕ) : GaussianInt :=
  (d.x ^ a * X ^ b * ∏ i,
    C ((d.L i : GaussianInt) ^ (d.e i - (α i - δ i)) * (α i).choose (δ i)) *
      (C (q i) * d.ell i) ^ (α i - δ i)).coeff k

open Polynomial in
private theorem cleared_entry_numerator_expansion {m : ℕ} (d : ClearingData m) (lambda : GaussianInt)
    (p u q : Fin m → GaussianInt) (base : GaussianInt) (n : Fin m → ℕ)
    (hp : ∀ i, p i = u i * base ^ n i)
    (k a b : ℕ) (β α : Fin m → ℕ) (hα : ∀ i, α i ≤ d.e i) :
    clearedEntry d (fun i => lambda * p i) q k a b β α =
      ∑ δ : (∀ i, Fin (α i + 1)),
        (base ^ exponent n β (fun i => δ i) *
          numeratorRowCoeff lambda u β (fun i => δ i)) *
        numeratorColumnCoeff d q k a b (fun i => δ i) α := by
  classical
  have hbin (i : Fin m) := entryNumeratorBinomial (C (d.L i : GaussianInt))
    (C (lambda * p i))
    (C (q i) * d.ell i)
    (d.e i) (α i) (β i) (hα i)
  simp only [← C_eq_natCast, ← map_pow, ← map_mul] at hbin
  simp_rw [clearedEntry, hbin, Fintype.prod_sum, Finset.mul_sum, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro δ _
  let c (i : Fin m) : GaussianInt :=
    ((δ i).val.choose (β i) : GaussianInt) * (lambda * p i) ^ ((δ i).val - β i)
  let P (i : Fin m) : Polynomial GaussianInt :=
    C ((d.L i : GaussianInt) ^ (d.e i - (α i - (δ i).val)) * (α i).choose (δ i).val) *
      (C (q i) * d.ell i) ^ (α i - (δ i).val)
  change ((d.x ^ a * X ^ b) *
      ∏ i, C (c i) * P i).coeff k = _
  rw [Finset.prod_mul_distrib, ← map_prod, show _ * (C (∏ i, c i) * ∏ i, P i) =
      C (∏ i, c i) * ((d.x ^ a * X ^ b) * ∏ i, P i) by ring,
    coeff_C_mul]
  have hc : (∏ i, c i) = base ^ exponent n β (fun i => δ i) *
      numeratorRowCoeff lambda u β (fun i => δ i) := by
    simp only [c, hp, numeratorRowCoeff, mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exponent]
    ring
  rw [hc]
  rfl

private abbrev RowIndex {m : ℕ} (N : ℕ) (v0 theta H : ℝ) (Q : Fin m → ℕ) :=
  LemniscateDeterminant.Row N v0 theta (logWeights Q) H

private def numeratorMinorRow {m N : ℕ} {v0 theta H : ℝ} {Q : Fin m → ℕ}
    (p : Fin m → GaussianInt) (r : RowIndex N v0 theta H Q) (t : NumeratorLabel v0 (logWeights Q) H) :
    GaussianInt :=
  if t.1.val = r.2.1 0 then
    numeratorRowCoeff (gridInteger N r.1) p (fun i => r.2.1 i.succ) t.2
  else 0

private def numeratorMinorColumn {m : ℕ} {w0 v0 H : ℝ} {Q : Fin m → ℕ}
    (d : ClearingData m) (q : Fin m → GaussianInt) (t : NumeratorLabel v0 (logWeights Q) H)
    (u : Column w0 (logWeights Q) H) : GaussianInt :=
  if ∀ i, t.2.val i ≤ additiveDegree u i then
    numeratorColumnCoeff d q t.1 (xDegree u) (yDegree u) t.2 (additiveDegree u)
  else 0

private theorem sum_numerator_labels_eq {m N : ℕ} {w0 v0 theta H : ℝ}
    {Q : Fin m → ℕ} (hq : ∀ i, 2 ≤ Q i) (hw0 : 0 < w0) (hv0 : 0 < v0)
    (htheta : 0 < theta) (r : RowIndex N v0 theta H Q) (u : Column w0 (logWeights Q) H)
    (d : ClearingData m) (p q : Fin m → GaussianInt) (base : GaussianInt) (n : Fin m → ℕ) :
    (∑ t : NumeratorLabel v0 (logWeights Q) H,
      (base ^ exponent n (fun i => r.2.1 i.succ) t.2 *
        numeratorMinorRow p r t) * (numeratorMinorColumn d q t u)) =
      ∑ δ : (∀ i, Fin (additiveDegree u i + 1)),
        (base ^ exponent n (fun i => r.2.1 i.succ) (fun i => δ i) *
          numeratorRowCoeff (gridInteger N r.1) p (fun i => r.2.1 i.succ) (fun i => δ i)) *
        (numeratorColumnCoeff d q (r.2.1 0) (xDegree u) (yDegree u)
          (fun i => δ i) (additiveDegree u)) := by
  classical
  let J := NumeratorLabel v0 (logWeights Q) H
  have hw (i : Fin m) := ceil_log_weight_pos (hq i)
  have hk : r.2.1 0 < ⌊H / v0⌋₊ + 1 := by
    apply Nat.lt_succ_of_le
    apply Nat.le_floor
    have hr := InterpolationMatrix.row_weight_lt hv0 htheta hw r
    have hsum : 0 ≤ ∑ i, logWeights Q i * (r.2.1 i.succ : ℝ) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _)
    change v0 * (r.2.1 0 : ℝ) + (∑ i, logWeights Q i * (r.2.1 i.succ : ℝ)) / theta < H at hr
    exact (le_div_iff₀ hv0).2 (by linarith [div_nonneg hsum htheta.le])
  let good (t : J) : Prop := t.1.val = r.2.1 0 ∧ ∀ i, t.2.val i ≤ additiveDegree u i
  let f (δ : ∀ i, Fin (additiveDegree u i + 1)) : J :=
    (⟨r.2.1 0, hk⟩, ⟨fun i => δ i, (mem_realWeightedSimplex hw).2 (by
      have hδ : ∑ i, logWeights Q i * ((δ i : ℕ) : ℝ) ≤
          ∑ i, logWeights Q i * (additiveDegree u i : ℝ) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (by exact_mod_cast Nat.le_of_lt_succ (δ i).isLt) (hw i).le
      exact hδ.trans ((le_add_of_nonneg_left (by positivity)).trans
        (source_weight_le hw0 hw u)))⟩)
  have hf (δ : ∀ i, Fin (additiveDegree u i + 1)) : good (f δ) :=
    ⟨rfl, fun i => Nat.le_of_lt_succ (δ i).isLt⟩
  have hrestrict :
      (∑ t ∈ Finset.univ.filter good,
        (base ^ exponent n (fun i => r.2.1 i.succ) t.2 *
          numeratorMinorRow p r t) * (numeratorMinorColumn d q t u)) =
      ∑ t : J, (base ^ exponent n (fun i => r.2.1 i.succ) t.2 *
        numeratorMinorRow p r t) * (numeratorMinorColumn d q t u) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro t _ ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, good] at ht
    by_cases hg : t.1.val = r.2.1 0
    · simp [numeratorMinorColumn, show ¬ ∀ i, t.2.val i ≤ additiveDegree u i from
        fun h => ht ⟨hg, h⟩]
    · simp [numeratorMinorRow, hg]
  rw [← hrestrict]
  symm
  apply Finset.sum_bij (fun δ _ => f δ)
  · intro δ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf δ⟩
  · intro δ _ σ _ h
    funext i
    exact Fin.ext (congrArg (fun t : J => t.2.val i) h)
  · intro t ht
    have hg := (Finset.mem_filter.mp ht).2
    refine ⟨fun i => ⟨t.2.val i, Nat.lt_succ_of_le (hg.2 i)⟩, Finset.mem_univ _, ?_⟩
    exact Prod.ext (Fin.ext hg.1.symm) (Subtype.ext rfl)
  · intro δ _
    simp only [numeratorMinorRow, numeratorMinorColumn, ite_eq_left (hf δ).1, ite_eq_left (hf δ).2]
    rfl

theorem numerator_power_dvd {ν cost : ℝ} (d : ScalarData ν cost) (S : ℕ) (H : ℝ)
    (p q u : Fin d.B.m → GaussianInt) (hq : ∀ i, 2 ≤ modulus (q i))
    (base : GaussianInt) (n : Fin d.B.m → ℕ) (hpn : ∀ i, p i = u i * base ^ n i)
    (sel : Row d (weightProxy q) H → Column d (weightProxy q) H) (L : ℕ)
    (hL : ∀ g : Row d (weightProxy q) H →
      NumeratorLabel (d.B.v0 : ℝ) (logWeights (weightProxy q)) H,
      Function.Injective g → (∀ r i, r.2.1 i.succ ≤ (g r).2.val i) →
      L ≤ ∑ r, exponent n (fun i => r.2.1 i.succ) (g r).2) :
    base ^ L ∣ (clearedMinor d S H p q sel).det := by
  classical
  let Q := weightProxy q
  let R := Row d Q H
  let J := NumeratorLabel (d.B.v0 : ℝ) (logWeights Q) H
  let data := clearingData S (localLogOrders Q (1 / (d.B.theta : ℝ)) d.B.v0)
    (fun i => ⌊H / logWeights Q i⌋₊)
  let e (r : R) (t : J) := exponent n (fun i => r.2.1 i.succ) t.2
  let v (t : J) (s : R) := numeratorMinorColumn data q t (sel s)
  have hQ := weightProxy_two_le hq
  have hw0 : 0 < (d.B.w0 : ℝ) := by exact_mod_cast d.B.w0_pos
  have hv0 : 0 < (d.B.v0 : ℝ) := by exact_mod_cast d.B.v0_pos
  have hθ : 0 < (d.B.theta : ℝ) := by exact_mod_cast d.B.theta_pos
  have hA : clearedMinor d S H p q sel =
      fun r => ∑ t, (base ^ e r t * numeratorMinorRow u r t) • v t := by
    apply Matrix.ext
    intro r s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, v]
    rw [sum_numerator_labels_eq hQ hw0 hv0 hθ]
    exact cleared_entry_numerator_expansion data (gridInteger d.N r.1) p u q base n hpn _
      _ _ _ _ (column_coordinate_le_floor hw0 (fun i => ceil_log_weight_pos (hQ i)) (sel s))
  rw [hA]
  apply supported_power_dvd_det _ L e (numeratorMinorRow u) v
  intro g hg hsup
  apply hL g hg
  intro r i
  by_contra! hi
  apply hsup r
  unfold numeratorMinorRow
  split
  · exact numeratorRowCoeff_eq_zero _ _ _ _ (fun hh => (not_le_of_gt hi) (hh i))
  · rfl

end LemniscateDyadic.GaussianProof
