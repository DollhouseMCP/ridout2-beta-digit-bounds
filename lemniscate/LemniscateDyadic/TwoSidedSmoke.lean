import LemniscateDyadic.Determinant
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

noncomputable section

namespace LemniscateDyadic

open Polynomial
open scoped BigOperators

private def order (r : Fin 3) : ℕ := (![0, 0, 1] : Fin 3 → ℕ) r
private def center (r : Fin 3) : GaussianInt := (![1, 2, 3] : Fin 3 → GaussianInt) r

/-- The cleared Taylor entries for β = 0, x = 1, ℓ = t, L = 1,
p = 5, and q = 6. Column s has additive degree s. -/
private def cleared : Matrix (Fin 3) (Fin 3) GaussianInt :=
  fun r s => ((C (center r * 5) + C 6 * X) ^ s.val).coeff (order r)

private def denominatorRow (r t : Fin 3) : GaussianInt := if t.val = order r then 1 else 0

private def denominatorColumn (t s : Fin 3) (z : GaussianInt) : GaussianInt :=
  (s.val.choose t.val : GaussianInt) * (z * 5) ^ (s.val - t.val)

-- Include λ in the denominator label. The zero row label excludes other centers.
private def denRow (r : Fin 3) (t : Fin 3 × Fin 3) : GaussianInt :=
  if t.1 = r then denominatorRow r t.2 else 0

private def numRow (r : Fin 3) (t : Fin 2 × Fin 3) : GaussianInt :=
  if t.1.val = order r then center r ^ t.2.val else 0

private def numColumn (t : Fin 2 × Fin 3) (s : Fin 3) : GaussianInt :=
  (s.val.choose t.2.val : GaussianInt) * ((C 6 * X) ^ (s.val - t.2.val)).coeff t.1.val

private theorem numColumn_eq (t : Fin 2 × Fin 3) (s : Fin 3) :
    numColumn t s = (s.val.choose t.2.val : GaussianInt) *
      (if t.1.val = s.val - t.2.val then 6 ^ (s.val - t.2.val) else 0) := by
  rw [numColumn, mul_pow, ← map_pow, coeff_C_mul_X_pow]
  split <;> push_cast <;> rfl

private theorem square_coeff (a b : GaussianInt) (k : ℕ) :
    ((C a + C b * X) ^ 2).coeff k =
      (if k = 0 then a ^ 2 else 0) + (if k = 1 then 2 * a * b else 0) +
        (if k = 2 then b ^ 2 else 0) := by
  have h : (C a + C b * X) ^ 2 = C (a ^ 2) + C (2 * a * b) * X + C (b ^ 2) * X ^ 2 := by
    simp only [map_mul, map_pow, map_ofNat]
    ring
  rw [h]
  simp only [coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]

private theorem denominatorExpansion :
    cleared = fun r => ∑ t : Fin 3 × Fin 3,
      (6 ^ t.2.val * denRow r t) • (fun s => denominatorColumn t.2 s (center t.1)) := by
  apply Matrix.ext
  intro r s
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases r <;> fin_cases s <;>
    simp [-map_mul, cleared, denRow, denominatorRow, denominatorColumn, Fintype.sum_prod_type,
      Fin.sum_univ_three, order, center, coeff_C, coeff_X, coeff_one, square_coeff];
    decide +kernel

private theorem numeratorExpansion :
    cleared = fun r => ∑ t : Fin 2 × Fin 3,
      (5 ^ t.2.val * numRow r t) • numColumn t := by
  apply Matrix.ext
  intro r s
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases r <;> fin_cases s <;>
    simp [-map_mul, cleared, numRow, numColumn_eq, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_three, order, center, coeff_C, coeff_X, coeff_one, square_coeff] <;> decide +kernel

theorem twosided_smoke :
    cleared = !![1, 5, 25; 1, 10, 100; 0, 6, 180] ∧
    cleared.det = 450 ∧ (30 : GaussianInt) ∣ cleared.det := by
  have hrows : cleared = !![1, 5, 25; 1, 10, 100; 0, 6, 180] := by
    rw [denominatorExpansion]
    apply Matrix.ext
    intro r s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases r <;> fin_cases s <;> decide +kernel
  have hq : (6 : GaussianInt) ∣ cleared.det := by
    rw [denominatorExpansion]
    simpa only [pow_one] using
      (supported_power_dvd_det (6 : GaussianInt) 1 (fun _ t => t.2.val) denRow
        (fun t s => denominatorColumn t.2 s (center t.1)) (by
          intro f _ hf
          have h : (f 2).2.val = 1 := by
            by_contra hn
            exact hf 2 (by simp [denRow, denominatorRow, order, hn])
          simpa [h] using (Finset.single_le_sum (f := fun r => (f r).2.val)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ 2))))
  have hp : (5 : GaussianInt) ∣ cleared.det := by
    rw [numeratorExpansion]
    simpa only [pow_one] using
      (supported_power_dvd_det (5 : GaussianInt) 1 (fun _ t => t.2.val) numRow numColumn (by
        intro f hf hs
        by_contra! h
        have hzero (r : Fin 3) : (f r).2 = 0 := Fin.ext (Nat.eq_zero_of_le_zero
          ((Finset.single_le_sum (f := fun i => (f i).2.val)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)).trans (Nat.lt_succ_iff.mp h)))
        have ht (r : Fin 3) : (f r).1.val = order r := by
          by_contra hn
          exact hs r (by simp [numRow, hn])
        exact (by decide : (0 : Fin 3) ≠ 1) (hf (Prod.ext
          (Fin.ext ((ht 0).trans (ht 1).symm)) ((hzero 0).trans (hzero 1).symm)))))
  have hcoprime : IsCoprime (5 : GaussianInt) 6 :=
    ⟨-1, 1, by decide +kernel⟩
  refine ⟨hrows, ?_, ?_⟩
  · rw [hrows, Matrix.det_fin_three]
    decide +kernel
  · have h := hcoprime.mul_dvd hp hq
    convert h using 1
    decide +kernel

end LemniscateDyadic
