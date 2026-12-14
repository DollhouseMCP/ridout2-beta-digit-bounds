import LemniscateDyadic.Entry
import LemniscateDyadic.Labels
import LemniscateDyadic.Determinant
import Mathlib.RingTheory.Coprime.Lemmas

noncomputable section

namespace LemniscateDyadic

open QuadraticPi OAI.PiExponent
open LemniscateArithmetic LemniscateDeterminant MatrixArithmetic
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

private def coeffRow {m N : ℕ} {w0 v0 theta H : ℝ} {q : Fin m → ℕ}
    (d : ClearedData m) (c : Fin m → ℕ) (r : RowIndex N v0 theta H q)
    (t : LabelIndex N w0 H q) : Gaussian :=
  if t.1 = r.1 then
    rowCoeff d c (r.2.1 0) (xDegree t.2) (yDegree t.2)
      (fun i => r.2.1 i.succ) (additiveDegree t.2)
  else 0

private def coeffColumn {m N : ℕ} {w0 H : ℝ} {q : Fin m → ℕ}
    (d : ClearedData m) (p : Fin m → ℤ) (t : LabelIndex N w0 H q)
    (u : LemniscateDeterminant.Column w0 (logWeights q) H) : Gaussian :=
  if xDegree t.2 = xDegree u ∧ yDegree t.2 = yDegree u ∧
      (∀ i, additiveDegree t.2 i ≤ additiveDegree u i) then
    columnCoeff d (fun i => (⟨gaussianCenter N t.1, gaussianCenter_mem N t.1⟩ : Gaussian) *
      (p i : Gaussian)) (additiveDegree t.2) (additiveDegree u)
  else 0

private theorem sum_labels_eq {m N : ℕ} {w0 v0 theta H : ℝ}
    {q : Fin m → ℕ} (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (r : RowIndex N v0 theta H q)
    (u : LemniscateDeterminant.Column w0 (logWeights q) H)
    (d : ClearedData m) (p : Fin m → ℤ) (base : ℕ) (c n : Fin m → ℕ) :
    (∑ t : LabelIndex N w0 H q,
      ((base : Gaussian) ^ exponent n (fun i => r.2.1 i.succ) (additiveDegree t.2) *
        coeffRow d c r t) * coeffColumn d p t u) =
      ∑ τ : (∀ i, Fin (additiveDegree u i + 1)),
        ((base : Gaussian) ^ exponent n (fun i => r.2.1 i.succ) (fun i => τ i) *
          rowCoeff d c (r.2.1 0) (xDegree u) (yDegree u) (fun i => r.2.1 i.succ)
            (fun i => τ i)) *
        columnCoeff d (fun i => (⟨gaussianCenter N r.1, gaussianCenter_mem N r.1⟩ : Gaussian) *
          (p i : Gaussian)) (fun i => τ i) (additiveDegree u) := by
  classical
  let good (t : LabelIndex N w0 H q) : Prop :=
    t.1 = r.1 ∧ xDegree t.2 = xDegree u ∧ yDegree t.2 = yDegree u ∧
      (∀ i, additiveDegree t.2 i ≤ additiveDegree u i)
  let f (τ : ∀ i, Fin (additiveDegree u i + 1)) : LabelIndex N w0 H q :=
    (r.1, lowerColumn hw0 (fun i => ceil_log_weight_pos (hq i)) u
      (fun i => τ i) (fun i => Nat.le_of_lt_succ (τ i).isLt))
  have hf (τ : ∀ i, Fin (additiveDegree u i + 1)) : good (f τ) :=
    ⟨rfl, rfl, rfl, fun i => Nat.le_of_lt_succ (τ i).isLt⟩
  have hrestrict :
      (∑ t ∈ Finset.univ.filter good,
        ((base : Gaussian) ^ exponent n (fun i => r.2.1 i.succ) (additiveDegree t.2) *
          coeffRow d c r t) * coeffColumn d p t u) =
      ∑ t : LabelIndex N w0 H q,
        ((base : Gaussian) ^ exponent n (fun i => r.2.1 i.succ) (additiveDegree t.2) *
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
    have hi := congrArg (fun t : LabelIndex N w0 H q => additiveDegree t.2 i) h
    exact Fin.ext hi
  · intro t ht
    have hg := (Finset.mem_filter.mp ht).2
    refine ⟨fun i => ⟨additiveDegree t.2 i, Nat.lt_succ_of_le (hg.2.2.2 i)⟩,
      Finset.mem_univ _, ?_⟩
    exact Prod.ext hg.1.symm (column_ext hg.2.1.symm hg.2.2.1.symm (fun _ => rfl))
  · intro τ _
    simp only [coeffRow, coeffColumn, ite_eq_left (hf τ).1, ite_eq_left (hf τ).2]
    rfl

open Matrix in
/-- A lower bound on the total exponent of each supported injective label assignment
gives the same power of the integer base in the cleared Gaussian determinant. -/
theorem selected_minor_power {m N S : ℕ} {w0 v0 theta F H : ℝ}
    (base : ℕ) (p : Fin m → ℤ) (q c n : Fin m → ℕ) (hq : ∀ i, 2 ≤ q i)
    (hqn : ∀ i, q i = c i * base ^ n i) (hw0 : 0 < w0)
    (selection : RowIndex N v0 theta H q → LemniscateDeterminant.Column w0 (logWeights q) H)
    (L : ℕ)
    (hL : ∀ g : RowIndex N v0 theta H q → LabelIndex N w0 H q,
      Function.Injective g →
      (∀ r i, r.2.1 i.succ ≤ additiveDegree (g r).2 i) →
      L ≤ ∑ r, exponent n (fun i => r.2.1 i.succ) (additiveDegree (g r).2)) :
    ∃ z ∈ quadraticOrder 1,
      (∏ r : RowIndex N v0 theta H q,
        (denominator q (truncationOrders q F v0) H *
          rowScale q (fun i => r.2.1 i.succ) : ℝ)) *
        (∏ r : RowIndex N v0 theta H q, columnScale q (additiveDegree (selection r))) *
        (LemniscateDeterminant.selectedMinor N S w0 v0 theta F H p q selection).det = (base : ℂ) ^ L * z := by
  classical
  let φ : Gaussian →+* ℂ := (quadraticOrder 1).subtype
  let T := localLogOrders q F v0
  let L₀ (i : Fin m) := Nat.lcmUpto (T i - 1)
  obtain ⟨x, hx⟩ := baseTrunc_mem φ S
  let ell (i : Fin m) := (cleared_logTrunc_mem φ (T i)).choose
  have hℓ (i : Fin m) : (ell i).map φ = Polynomial.C (L₀ i : ℂ) * logTrunc (T i) :=
    (cleared_logTrunc_mem φ (T i)).choose_spec
  let d : ClearedData m := ⟨x, ell, L₀, fun i => ⌊H / logWeights q i⌋₊, q⟩
  let e (r : RowIndex N v0 theta H q) (t : LabelIndex N w0 H q) :=
    exponent n (fun i => r.2.1 i.succ) (additiveDegree t.2)
  let A : Matrix (RowIndex N v0 theta H q) (RowIndex N v0 theta H q) Gaussian :=
    fun r => ∑ t, ((base : Gaussian) ^ e r t * coeffRow d c r t) •
      (fun s => coeffColumn d p t (selection s))
  have hdiv : (base : Gaussian) ^ L ∣ A.det := by
    apply supported_power_dvd_det (base : Gaussian) L e (coeffRow d c)
      (fun t s => coeffColumn d p t (selection s))
    intro g hg hsup
    apply hL g hg
    intro r i
    by_contra! hi
    apply hsup r
    unfold coeffRow
    split
    · exact rowCoeff_eq_zero _ _ _ _ _ _ _ (fun hh => (not_le_of_gt hi) (hh i))
    · rfl
  have hentry (r s : RowIndex N v0 theta H q) :
      φ (A r s) =
        ((denominator q (truncationOrders q F v0) H * rowScale q (fun i => r.2.1 i.succ) : ℝ) : ℂ) *
          ((columnScale q (additiveDegree (selection s)) : ℝ) *
            LemniscateDeterminant.selectedMinor N S w0 v0 theta F H p q selection r s) := by
    simp only [A, e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_labels_eq hq hw0]
    have hh := cleared_entry_expansion S T
      (⟨gaussianCenter N r.1, gaussianCenter_mem N r.1⟩ : Gaussian) p d base c n hqn
      (fun i => show q i ≠ 0 from by have := hq i; omega) hx hℓ (r.2.1 0) (xDegree (selection s))
      (yDegree (selection s)) (fun i => r.2.1 i.succ) (additiveDegree (selection s))
      (column_coordinate_le_floor hw0 (fun i => ceil_log_weight_pos (hq i)) (selection s))
    rw [← hh]
    have hcenter : gaussianCast ⟨gaussianCenter N r.1, gaussianCenter_mem N r.1⟩ =
        gaussianCenter N r.1 := rfl
    simp only [hcenter, d, L₀, T, localLogOrders, Nat.add_sub_cancel, denominator, rowScale,
      columnScale, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_prod,
      Complex.ofReal_pow, Complex.ofReal_natCast, LemniscateDeterminant.selectedMinor,
      LemniscateDeterminant.matrix,
      Matrix.submatrix_apply, id_eq, div_eq_mul_inv]
    ring
  obtain ⟨z, hz⟩ := hdiv
  refine ⟨φ z, z.property, ?_⟩
  have hm := congrArg φ hz
  simp only [map_mul, map_pow, map_natCast] at hm
  rw [φ.map_det] at hm
  change (A.map φ).det = _ at hm
  rw [show A.map φ = _ from Matrix.ext hentry, det_row_column_scale] at hm
  simpa only [Complex.ofReal_prod] using hm

private def clearedData {m : ℕ} (S : ℕ) (F v0 H : ℝ) (q : Fin m → ℕ) :
    ClearedData m ℤ :=
  let T := localLogOrders q F v0
  ⟨(baseTrunc_mem (Int.castRingHom ℂ) S).choose,
    fun i => (cleared_logTrunc_mem (Int.castRingHom ℂ) (T i)).choose,
    fun i => Nat.lcmUpto (T i - 1), fun i => ⌊H / logWeights q i⌋₊, q⟩

private def gridCenter {N : ℕ} (j : Fin (N ^ 2)) : Gaussian :=
  ⟨gaussianCenter N j, gaussianCenter_mem N j⟩

/-- Both prime-power extractions use these literal, identically cleared entries. -/
def clearedMinor {m N : ℕ} (S : ℕ) {w0 v0 theta : ℝ} (F H : ℝ)
    (p : Fin m → ℤ) {q : Fin m → ℕ}
    (selection : RowIndex N v0 theta H q → Column w0 (logWeights q) H) :
    Matrix (RowIndex N v0 theta H q) (RowIndex N v0 theta H q) Gaussian :=
  fun r s => clearedEntry (clearedData S F v0 H q) (gridCenter r.1) p
    (r.2.1 0) (xDegree (selection s)) (yDegree (selection s))
    (fun i => r.2.1 i.succ) (additiveDegree (selection s))

theorem map_clearedMinor_det {m N S : ℕ} {w0 v0 theta F H : ℝ}
    (p : Fin m → ℤ) (q : Fin m → ℕ) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : RowIndex N v0 theta H q → Column w0 (logWeights q) H) :
    gaussianCast (clearedMinor S F H p selection).det =
      (∏ r : RowIndex N v0 theta H q,
        (denominator q (truncationOrders q F v0) H *
          rowScale q (fun i => r.2.1 i.succ) : ℝ)) *
        (∏ r : RowIndex N v0 theta H q, columnScale q (additiveDegree (selection r))) *
        (selectedMinor N S w0 v0 theta F H p q selection).det := by
  classical
  rw [gaussianCast.map_det]
  have hentry (r s : RowIndex N v0 theta H q) :
      gaussianCast (clearedMinor S F H p selection r s) =
        ((denominator q (truncationOrders q F v0) H * rowScale q (fun i => r.2.1 i.succ) : ℝ) : ℂ) *
          ((columnScale q (additiveDegree (selection s)) : ℝ) *
            selectedMinor N S w0 v0 theta F H p q selection r s) := by
    have hh := map_clearedEntry S (localLogOrders q F v0)
      (gridCenter r.1) p (clearedData S F v0 H q)
      (fun i => show q i ≠ 0 from by have := hq i; omega)
      (baseTrunc_mem (Int.castRingHom ℂ) S).choose_spec
      (fun i => (cleared_logTrunc_mem (Int.castRingHom ℂ) (localLogOrders q F v0 i)).choose_spec)
      (r.2.1 0) (xDegree (selection s)) (yDegree (selection s))
      (fun i => r.2.1 i.succ) (additiveDegree (selection s))
      (column_coordinate_le_floor hw0 (fun i => ceil_log_weight_pos (hq i)) (selection s))
    change gaussianCast (clearedMinor S F H p selection r s) = _ at hh
    rw [hh]
    have hcenter : gaussianCast (gridCenter r.1) = gaussianCenter N r.1 := rfl
    simp only [hcenter, clearedData, localLogOrders, Nat.add_sub_cancel, denominator, rowScale,
      columnScale, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_prod,
      Complex.ofReal_pow, Complex.ofReal_natCast, LemniscateDeterminant.selectedMinor,
      LemniscateDeterminant.matrix,
      Matrix.submatrix_apply, id_eq, div_eq_mul_inv]
    ring
  change ((clearedMinor S F H p selection).map gaussianCast).det = _
  rw [show (clearedMinor S F H p selection).map gaussianCast = _ from Matrix.ext hentry,
    det_row_column_scale]
  simp only [Complex.ofReal_prod]

private def numeratorMinorRow {m N : ℕ} {v0 theta H : ℝ} {q : Fin m → ℕ}
    (p : Fin m → ℤ) (r : RowIndex N v0 theta H q) (t : NumeratorLabel v0 (logWeights q) H) :
    Gaussian :=
  if t.1.val = r.2.1 0 then
    numeratorRowCoeff (gridCenter r.1) p (fun i => r.2.1 i.succ) t.2
  else 0

private def numeratorMinorColumn {m : ℕ} {w0 v0 H : ℝ} {q : Fin m → ℕ}
    (d : ClearedData m ℤ) (t : NumeratorLabel v0 (logWeights q) H)
    (u : Column w0 (logWeights q) H) : ℤ :=
  if ∀ i, t.2.val i ≤ additiveDegree u i then
    numeratorColumnCoeff d t.1 (xDegree u) (yDegree u) t.2 (additiveDegree u)
  else 0

private theorem sum_numerator_labels_eq {m N : ℕ} {w0 v0 theta H : ℝ}
    {q : Fin m → ℕ} (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0) (hv0 : 0 < v0)
    (htheta : 0 < theta) (r : RowIndex N v0 theta H q) (u : Column w0 (logWeights q) H)
    (d : ClearedData m ℤ) (p : Fin m → ℤ) (base : ℕ) (n : Fin m → ℕ) :
    (∑ t : NumeratorLabel v0 (logWeights q) H,
      ((base : Gaussian) ^ exponent n (fun i => r.2.1 i.succ) t.2 *
        numeratorMinorRow p r t) * (numeratorMinorColumn d t u : Gaussian)) =
      ∑ δ : (∀ i, Fin (additiveDegree u i + 1)),
        ((base : Gaussian) ^ exponent n (fun i => r.2.1 i.succ) (fun i => δ i) *
          numeratorRowCoeff (gridCenter r.1) p (fun i => r.2.1 i.succ) (fun i => δ i)) *
        (numeratorColumnCoeff d (r.2.1 0) (xDegree u) (yDegree u)
          (fun i => δ i) (additiveDegree u) : Gaussian) := by
  classical
  let J := NumeratorLabel v0 (logWeights q) H
  have hw (i : Fin m) := ceil_log_weight_pos (hq i)
  have hk : r.2.1 0 < ⌊H / v0⌋₊ + 1 := by
    apply Nat.lt_succ_of_le
    apply Nat.le_floor
    have hr := InterpolationMatrix.row_weight_lt hv0 htheta hw r
    have hsum : 0 ≤ ∑ i, logWeights q i * (r.2.1 i.succ : ℝ) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _)
    change v0 * (r.2.1 0 : ℝ) + (∑ i, logWeights q i * (r.2.1 i.succ : ℝ)) / theta < H at hr
    exact (le_div_iff₀ hv0).2 (by linarith [div_nonneg hsum htheta.le])
  let good (t : J) : Prop := t.1.val = r.2.1 0 ∧ ∀ i, t.2.val i ≤ additiveDegree u i
  let f (δ : ∀ i, Fin (additiveDegree u i + 1)) : J :=
    (⟨r.2.1 0, hk⟩, ⟨fun i => δ i, (mem_realWeightedSimplex hw).2 (by
      have hδ : ∑ i, logWeights q i * ((δ i : ℕ) : ℝ) ≤
          ∑ i, logWeights q i * (additiveDegree u i : ℝ) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (by exact_mod_cast Nat.le_of_lt_succ (δ i).isLt) (hw i).le
      exact hδ.trans ((le_add_of_nonneg_left (by positivity)).trans
        (source_weight_le hw0 hw u)))⟩)
  have hf (δ : ∀ i, Fin (additiveDegree u i + 1)) : good (f δ) :=
    ⟨rfl, fun i => Nat.le_of_lt_succ (δ i).isLt⟩
  have hrestrict :
      (∑ t ∈ Finset.univ.filter good,
        ((base : Gaussian) ^ exponent n (fun i => r.2.1 i.succ) t.2 *
          numeratorMinorRow p r t) * (numeratorMinorColumn d t u : Gaussian)) =
      ∑ t : J, ((base : Gaussian) ^ exponent n (fun i => r.2.1 i.succ) t.2 *
        numeratorMinorRow p r t) * (numeratorMinorColumn d t u : Gaussian) := by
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

theorem cleared_minor_numerator_power {m N S : ℕ} {w0 v0 theta F H : ℝ}
    (base : ℕ) (p u : Fin m → ℤ) (q n : Fin m → ℕ) (hq : ∀ i, 2 ≤ q i)
    (hp : ∀ i, p i = u i * (base : ℤ) ^ n i)
    (hw0 : 0 < w0) (hv0 : 0 < v0) (htheta : 0 < theta)
    (selection : RowIndex N v0 theta H q → Column w0 (logWeights q) H) (L : ℕ)
    (hL : ∀ g : RowIndex N v0 theta H q → NumeratorLabel v0 (logWeights q) H,
      Function.Injective g → (∀ r i, r.2.1 i.succ ≤ (g r).2.val i) →
      L ≤ ∑ r, exponent n (fun i => r.2.1 i.succ) (g r).2) :
    (base : Gaussian) ^ L ∣ (clearedMinor S F H p selection).det := by
  classical
  let R := RowIndex N v0 theta H q
  let J := NumeratorLabel v0 (logWeights q) H
  let d := clearedData S F v0 H q
  let e (r : R) (t : J) := exponent n (fun i => r.2.1 i.succ) t.2
  let v (t : J) (s : R) : Gaussian := numeratorMinorColumn d t (selection s)
  have hA : clearedMinor S F H p selection =
      fun r => ∑ t, ((base : Gaussian) ^ e r t * numeratorMinorRow u r t) • v t := by
    apply Matrix.ext
    intro r s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, v]
    rw [sum_numerator_labels_eq hq hw0 hv0 htheta]
    exact cleared_entry_numerator_expansion d (gridCenter r.1) p u base n hp _
      _ _ _ _ (column_coordinate_le_floor hw0 (fun i => ceil_log_weight_pos (hq i)) (selection s))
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

theorem cleared_minor_denominator_power {m N S : ℕ} {w0 v0 theta F H : ℝ}
    (base : ℕ) (p : Fin m → ℤ) (q c n : Fin m → ℕ) (hq : ∀ i, 2 ≤ q i)
    (hqn : ∀ i, q i = c i * base ^ n i) (hw0 : 0 < w0)
    (selection : RowIndex N v0 theta H q → Column w0 (logWeights q) H) (L : ℕ)
    (hL : ∀ g : RowIndex N v0 theta H q → LabelIndex N w0 H q,
      Function.Injective g → (∀ r i, r.2.1 i.succ ≤ additiveDegree (g r).2 i) →
      L ≤ ∑ r, exponent n (fun i => r.2.1 i.succ) (additiveDegree (g r).2)) :
    (base : Gaussian) ^ L ∣ (clearedMinor S F H p selection).det := by
  obtain ⟨z, hz, he⟩ := selected_minor_power base p q c n hq hqn hw0 selection L hL
  refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
  change gaussianCast (clearedMinor S F H p selection).det =
    gaussianCast ((base : Gaussian) ^ L * ⟨z, hz⟩)
  rw [map_clearedMinor_det p q hq hw0 selection, map_mul, map_pow, map_natCast]
  exact he

/-- Bézout over the integers stays valid in the Gaussian order, including for
rational primes that split or ramify there. -/
theorem rational_prime_power_product_dvd (P : Finset ℕ) (L : ℕ → ℕ) (z : Gaussian)
    (hP : ∀ b ∈ P, Nat.Prime b) (hd : ∀ b ∈ P, (b : Gaussian) ^ L b ∣ z) :
    (∏ b ∈ P, (b : Gaussian) ^ L b) ∣ z := by
  apply Finset.prod_dvd_of_coprime _ hd
  intro a ha b hb hab
  have h : Nat.Coprime a b := (Nat.coprime_primes (hP a ha) (hP b hb)).2 hab
  have hz := (h.isCoprime.map (Int.castRingHom Gaussian)).pow
    (m := L a) (n := L b)
  simpa only [map_natCast, Int.cast_natCast] using hz

end LemniscateDyadic
