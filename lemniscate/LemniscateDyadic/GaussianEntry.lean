import LemniscateDyadic.Entry
import LemniscateDyadic.GaussianTransport

noncomputable section

namespace LemniscateDyadic.GaussianProof

open QuadraticPi OAI.PiExponent
open LemniscateArithmetic LemniscateInterpolationMatrix LemniscateDeterminant
open Polynomial
open scoped BigOperators

structure ClearingData (m : ℕ) where
  x : Polynomial GaussianInt
  ell : Fin m → Polynomial GaussianInt
  L : Fin m → ℕ
  e : Fin m → ℕ

def clearingData {m : ℕ} (S : ℕ) (T e : Fin m → ℕ) : ClearingData m :=
  ⟨(baseTrunc_mem GaussianInt.toComplex S).choose,
    fun i => (cleared_logTrunc_mem GaussianInt.toComplex (T i)).choose,
    fun i => Nat.lcmUpto (T i - 1), e⟩

def gridInteger (N : ℕ) (j : Fin (N ^ 2)) : GaussianInt :=
  ⟨(gridEquiv N j).1.val, (gridEquiv N j).2.val⟩

@[simp] theorem gridInteger_cast (N : ℕ) (j : Fin (N ^ 2)) :
    (gridInteger N j : ℂ) = gaussianCenter N j := by
  simp [gridInteger, gaussianCenter, LemniscateGrid.point, GaussianInt.toComplex_def₂]

def clearedEntry {m : ℕ} (d : ClearingData m) (z q : Fin m → GaussianInt)
    (k a b : ℕ) (β α : Fin m → ℕ) : GaussianInt :=
  ((d.x ^ a * X ^ b) * ∏ i,
    C ((d.L i : GaussianInt) ^ (d.e i - (α i - β i)) * (α i).choose (β i)) *
      (C ((d.L i : GaussianInt) * z i) + C (q i) * d.ell i) ^ (α i - β i)).coeff k

private def literalJet {m : ℕ} (S : ℕ) (c : Fin m → ℂ) (T : Fin m → ℕ) :
    LemniscateInterpolation.EllipticPolynomial m →ₐ[ℂ] MvPolynomial (Fin m) (Polynomial ℂ) :=
  MvPolynomial.aeval (Fin.cases (MvPolynomial.C (baseTrunc S))
    (Fin.cases (MvPolynomial.C X)
      (fun i => MvPolynomial.X i + MvPolynomial.C (C (c i) + logTrunc (T i)))))

private theorem flatten_literalJet {m : ℕ} (S : ℕ) (c : Fin m → ℂ) (T : Fin m → ℕ)
    (P : LemniscateInterpolation.EllipticPolynomial m) :
    FormalMatrixBridge.flatten m (literalJet S c T P) = truncatedJet S c T P := by
  have h : (FormalMatrixBridge.flatten m).comp (literalJet S c T) =
      truncatedJet S c T := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [AlgHom.comp_apply, literalJet, truncatedJet, MvPolynomial.aeval_X,
        Fin.cases_zero, FormalMatrixBridge.flatten_C]
    | succ i =>
      cases i using Fin.cases with
      | zero =>
        simp only [AlgHom.comp_apply, literalJet, truncatedJet, MvPolynomial.aeval_X,
          Fin.cases_succ, Fin.cases_zero, FormalMatrixBridge.flatten_C,
          Polynomial.coe_X, FormalLogJet.liftSeries_X]
      | succ i =>
        simp only [AlgHom.comp_apply, literalJet, truncatedJet, MvPolynomial.aeval_X,
          Fin.cases_succ, map_add, FormalMatrixBridge.flatten_X, FormalMatrixBridge.flatten_C,
          Polynomial.coe_C, FormalLogJet.liftSeries_C]
        ring
  exact DFunLike.congr_fun h P

theorem coeff_truncatedJet {m : ℕ} (S : ℕ) (c : Fin m → ℂ) (T : Fin m → ℕ)
    (r : Fin (m + 1) → ℕ) (e : Fin (m + 2) → ℕ) :
    MvPowerSeries.coeff (InterpolationMatrix.exponentVector r)
      (truncatedJet S c T (MvPolynomial.monomial (InterpolationMatrix.exponentVector e) 1)) =
    (∏ i : Fin m, ((e i.succ.succ).choose (r i.succ) : ℂ)) *
      ((baseTrunc S ^ e 0 * X ^ e (0 : Fin (m + 1)).succ) * ∏ i : Fin m,
        (C (c i) + logTrunc (T i)) ^ (e i.succ.succ - r i.succ)).coeff (r 0) := by
  classical
  rw [← flatten_literalJet, FormalMatrixBridge.coeff_flatten]
  have hmon :
      literalJet S c T (MvPolynomial.monomial (InterpolationMatrix.exponentVector e) 1) =
      MvPolynomial.C (baseTrunc S ^ e 0 * X ^ e (0 : Fin (m + 1)).succ) *
        ∏ i : Fin m, (MvPolynomial.X i + MvPolynomial.C (C (c i) + logTrunc (T i))) ^ e i.succ.succ := by
    rw [literalJet, MvPolynomial.aeval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [InterpolationMatrix.exponentVector_apply, Fin.cases_zero, Fin.cases_succ,
      map_one, one_mul, ← map_pow, map_mul]
    ring
  rw [hmon, MvPolynomial.coeff_C_mul, FormalMatrixBridge.exponentVector_tail]
  have hshift := Denominators.Shift.coeff_shifted_product
    (fun i => C (c i) + logTrunc (T i))
    (Interpolation.exponentVector fun i => r i.succ)
    (Interpolation.exponentVector fun i => e i.succ.succ)
  simp only [Denominators.exponentVector_apply] at hshift
  rw [show (Interpolation.exponentVector fun i : Fin m => r i.succ) =
      InterpolationMatrix.exponentVector (fun i : Fin m => r i.succ) by
        ext i
        simp [Denominators.exponentVector_apply]] at hshift
  rw [hshift]
  simp only [Finset.prod_mul_distrib,
    InterpolationMatrix.exponentVector_apply]
  rw [show (∏ i : Fin m, ((e i.succ.succ).choose (r i.succ) : Polynomial ℂ)) =
      C (∏ i : Fin m, ((e i.succ.succ).choose (r i.succ) : ℂ)) by simp,
    mul_left_comm, coeff_C_mul]

set_option maxHeartbeats 800000 in
theorem map_clearedEntry {m : ℕ} (S : ℕ) (T e : Fin m → ℕ)
    (z q : Fin m → GaussianInt) (hq : ∀ i, q i ≠ 0)
    (k a b : ℕ) (β α : Fin m → ℕ) (hα : ∀ i, α i ≤ e i) :
    (clearedEntry (clearingData S T e) z q k a b β α : ℂ) =
      ((∏ i, ((clearingData S T e).L i : ℂ) ^ e i) *
        ((∏ i, (q i : ℂ) ^ α i) / (∏ i, (q i : ℂ) ^ β i))) *
      ((∏ i, ((α i).choose (β i) : ℂ)) *
        ((baseTrunc S ^ a * X ^ b) * ∏ i,
          (C ((z i : ℂ) / (q i : ℂ)) + logTrunc (T i)) ^ (α i - β i)).coeff k) := by
  classical
  let d := clearingData S T e
  let f := GaussianInt.toComplex
  have hx : d.x.map f = baseTrunc S := (baseTrunc_mem f S).choose_spec
  have hℓ (i : Fin m) : (d.ell i).map f = C (d.L i : ℂ) * logTrunc (T i) :=
    (cleared_logTrunc_mem f (T i)).choose_spec
  change f (clearedEntry d z q k a b β α) = _
  unfold clearedEntry
  rw [← coeff_map]
  simp only [Polynomial.map_mul, Polynomial.map_pow, map_X,
    Polynomial.map_prod, map_C, map_natCast, map_mul, map_pow, Polynomial.map_add, hx, hℓ]
  simp only [Polynomial.map_natCast]
  by_cases hβ : ∀ i, β i ≤ α i
  · have hRatio : (∏ i, (q i : ℂ) ^ α i) / (∏ i, (q i : ℂ) ^ β i) =
        ∏ i, (q i : ℂ) ^ (α i - β i) := by
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun i _ =>
        (pow_sub₀ _ (GaussianInt.toComplex_eq_zero.not.mpr (hq i)) (hβ i)).symm
    have hf (i : Fin m) :
        C ((d.L i : ℂ) ^ (d.e i - (α i - β i)) * (α i).choose (β i)) *
          (C ((d.L i : ℂ) * (z i : ℂ)) +
            C (q i : ℂ) * (C (d.L i : ℂ) * logTrunc (T i))) ^ (α i - β i) =
        C ((d.L i : ℂ) ^ d.e i * (q i : ℂ) ^ (α i - β i) * (α i).choose (β i)) *
          (C ((z i : ℂ) / (q i : ℂ)) + logTrunc (T i)) ^ (α i - β i) := by
      have hq₀ := GaussianInt.toComplex_eq_zero.not.mpr (hq i)
      rw [show C ((d.L i : ℂ) * (z i : ℂ)) +
            C (q i : ℂ) * (C (d.L i : ℂ) * logTrunc (T i)) =
          C (d.L i : ℂ) * (C (q i : ℂ) *
            (C ((z i : ℂ) / (q i : ℂ)) + logTrunc (T i))) by
        rw [mul_add (C (q i : ℂ)), ← map_mul, mul_div_cancel₀ _ hq₀]
        simp only [map_mul]
        ring, mul_pow, mul_pow]
      simp only [map_mul, map_pow]
      have hL : C (d.L i : ℂ) ^ d.e i =
          C (d.L i : ℂ) ^ (d.e i - (α i - β i)) * C (d.L i : ℂ) ^ (α i - β i) := by
        rw [← pow_add]
        congr 1
        have hi : α i ≤ d.e i := hα i
        omega
      rw [hL]
      ring
    simp only [map_mul, map_pow, C_eq_natCast] at hf
    simp only [f]
    simp_rw [hf]
    rw [hRatio]
    let A (i : Fin m) := (d.L i : ℂ) ^ d.e i * (q i : ℂ) ^ (α i - β i) * (α i).choose (β i)
    let G (i : Fin m) := (C ((z i : ℂ) / (q i : ℂ)) + logTrunc (T i)) ^ (α i - β i)
    have hform : (baseTrunc S ^ a * X ^ b) *
        (∏ i, C (A i) * G i) =
        C (∏ i, A i) * ((baseTrunc S ^ a * X ^ b) * ∏ i, G i) := by
      rw [Finset.prod_mul_distrib, ← map_prod]
      ring
    simp only [← C_eq_natCast, ← map_pow, ← map_mul]
    simp only [GaussianInt.toComplex.map_pow]
    change ((baseTrunc S ^ a * X ^ b) * (∏ i, C (A i) * G i)).coeff k = _
    rw [hform, coeff_C_mul]
    simp only [A, G, d, clearingData, Finset.prod_mul_distrib]
    ring
  · push Not at hβ
    obtain ⟨i, hi⟩ := hβ
    have hz : (∏ j, ((α j).choose (β j) : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.choose_eq_zero_of_lt hi])
    rw [hz, zero_mul, mul_zero,
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.choose_eq_zero_of_lt hi]),
      mul_zero, coeff_zero]

def denominatorRowCoeff {m : ℕ} (d : ClearingData m) (c : Fin m → GaussianInt)
    (k a b : ℕ) (β τ : Fin m → ℕ) : GaussianInt :=
  ((d.x ^ a * X ^ b) * ∏ i, C ((d.L i : GaussianInt) ^ β i *
    (τ i).choose (β i)) * (C (c i) * d.ell i) ^ (τ i - β i)).coeff k

theorem denominatorRowCoeff_eq_zero {m : ℕ} (d : ClearingData m) (c : Fin m → GaussianInt)
    (k a b : ℕ) (β τ : Fin m → ℕ) (h : ¬ ∀ i, β i ≤ τ i) :
    denominatorRowCoeff d c k a b β τ = 0 := by
  classical
  push Not at h
  obtain ⟨i, hi⟩ := h
  unfold denominatorRowCoeff
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.choose_eq_zero_of_lt hi]),
    mul_zero, coeff_zero]

def denominatorColumnCoeff {m : ℕ} (d : ClearingData m) (z : Fin m → GaussianInt)
    (τ α : Fin m → ℕ) : GaussianInt :=
  ∏ i, (d.L i : GaussianInt) ^ (d.e i - τ i) * (α i).choose (τ i) * z i ^ (α i - τ i)

-- The existing ring identity is private in Entry. Resolve its kernel name locally.
local macro "entryBinomial" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LemniscateDyadic.Entry `LemniscateDyadic.binomial_clearing))

private theorem denominator_binomial {R : Type*} [CommRing R]
    (L z G : R) (e α β : ℕ) (hα : α ≤ e) :
    L ^ (e - (α - β)) * (α.choose β : R) * (L * z + G) ^ (α - β) =
      ∑ τ : Fin (α + 1), (L ^ (e - τ.val) * (α.choose τ.val : R) * z ^ (α - τ.val)) *
        (L ^ β * (τ.val.choose β : R) * G ^ (τ.val - β)) := by
  have h := entryBinomial
    (1 : R) (L * z) G α α β le_rfl
  simp only [one_pow, one_mul] at h
  rw [mul_assoc, h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  by_cases hβ : β ≤ τ.val
  · have he : e - (α - β) + (α - τ.val) = e - τ.val + β := by
      have := τ.isLt
      omega
    rw [mul_pow]
    have hL : L ^ (e - (α - β)) * L ^ (α - τ.val) = L ^ (e - τ.val) * L ^ β := by
      rw [← pow_add, ← pow_add, he]
    linear_combination
      ((α.choose τ.val : R) * z ^ (α - τ.val) * (τ.val.choose β : R) * G ^ (τ.val - β)) * hL
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hβ)]

theorem denominator_expansion {m : ℕ} (d : ClearingData m) (z q c : Fin m → GaussianInt)
    (base : GaussianInt) (n : Fin m → ℕ) (hq : ∀ i, q i = c i * base ^ n i)
    (k a b : ℕ) (β α : Fin m → ℕ) (hα : ∀ i, α i ≤ d.e i) :
    clearedEntry d z q k a b β α =
      ∑ τ : (∀ i, Fin (α i + 1)),
        (base ^ exponent n β (fun i => τ i) *
          denominatorRowCoeff d c k a b β (fun i => τ i)) *
            denominatorColumnCoeff d z (fun i => τ i) α := by
  classical
  have hbin (i : Fin m) := denominator_binomial (C (d.L i : GaussianInt)) (C (z i))
    (C (q i) * d.ell i) (d.e i) (α i) (β i) (hα i)
  simp only [← C_eq_natCast, ← map_pow, ← map_mul] at hbin
  simp_rw [clearedEntry, hbin, Fintype.prod_sum, Finset.mul_sum, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro τ _
  have hq' (i : Fin m) : (C (q i) * d.ell i) ^ ((τ i).val - β i) =
      C (base ^ (n i * ((τ i).val - β i))) * (C (c i) * d.ell i) ^ ((τ i).val - β i) := by
    rw [hq, map_mul, mul_right_comm, mul_pow, ← map_pow, ← pow_mul]
    exact mul_comm _ _
  simp_rw [hq']
  simp only [mul_assoc, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
  rw [show d.x ^ a * (X ^ b * _) = C (denominatorColumnCoeff d z (fun i => τ i) α *
      base ^ exponent n β (fun i => τ i)) *
      ((d.x ^ a * X ^ b) * ∏ i, C ((d.L i : GaussianInt) ^ β i * (τ i).val.choose (β i)) *
        (C (c i) * d.ell i) ^ ((τ i).val - β i)) by
    simp only [denominatorColumnCoeff, exponent, Finset.prod_mul_distrib, map_mul, map_prod,
      mul_assoc]
    ring, coeff_C_mul]
  unfold denominatorRowCoeff
  ring

end LemniscateDyadic.GaussianProof
