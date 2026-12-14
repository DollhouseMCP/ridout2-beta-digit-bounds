import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.NumberTheory.Zsqrtd.ToReal

/-! Integral models for the two real embeddings of ℚ(√2) and their
extensions fixing the Gaussian integers. -/

noncomputable section

namespace LemniscateDyadic.Quadratic

abbrev IntSqrtTwo := ℤ√(2 : ℤ)
abbrev GaussianSqrtTwo := QuadraticAlgebra GaussianInt 2 0

theorem two_nonsquare (n : ℤ) : 2 ≠ n * n := by
  intro h
  by_cases hp : n ≤ -2
  · nlinarith [mul_nonneg (show 0 ≤ -n - 2 by omega) (show 0 ≤ -n + 2 by omega)]
  by_cases hn : 2 ≤ n
  · nlinarith [mul_nonneg (show 0 ≤ n - 2 by omega) (show 0 ≤ n + 2 by omega)]
  interval_cases n <;> norm_num at h

def realEmbedding : IntSqrtTwo →+* ℝ := Zsqrtd.toReal (by norm_num)

@[simp] theorem realEmbedding_apply (x : IntSqrtTwo) :
    realEmbedding x = (x.re : ℝ) + (x.im : ℝ) * Real.sqrt 2 := by
  simp [realEmbedding]

theorem realEmbedding_injective : Function.Injective realEmbedding :=
  Zsqrtd.toReal_injective (by norm_num) two_nonsquare

def realConjugate : IntSqrtTwo →+* ℝ where
  toFun x := realEmbedding (star x)
  map_zero' := by simp
  map_one' := by simp
  map_add' _ _ := by rw [star_add, map_add]
  map_mul' _ _ := by rw [star_mul, map_mul, mul_comm]

@[simp] theorem realConjugate_apply (x : IntSqrtTwo) :
    realConjugate x = (x.re : ℝ) - (x.im : ℝ) * Real.sqrt 2 := by
  simp [realConjugate, sub_eq_add_neg]

theorem realConjugate_injective : Function.Injective realConjugate :=
  realEmbedding_injective.comp star_injective

theorem realEmbedding_mul_conjugate (x : IntSqrtTwo) :
    realEmbedding x * realConjugate x = (x.norm : ℝ) := by
  change realEmbedding x * realEmbedding (star x) = _
  rw [← map_mul, ← Zsqrtd.norm_eq_mul_conj, map_intCast]

/-- The Galois involution over ℤ[i]. -/
def gaussianConjugation : GaussianSqrtTwo ≃+* GaussianSqrtTwo where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_add' := star_add
  map_mul' x y := by rw [star_mul, mul_comm]

/-- The embedding with positive real square root. -/
def complexEmbedding : GaussianSqrtTwo →+* ℂ where
  toFun z := (z.re : ℂ) + (z.im : ℂ) * (Real.sqrt 2 : ℝ)
  map_one' := by
    change ((1 : GaussianInt) : ℂ) + ((0 : GaussianInt) : ℂ) * _ = 1
    rw [GaussianInt.toComplex_one, GaussianInt.toComplex_zero, zero_mul, add_zero]
  map_zero' := by
    change ((0 : GaussianInt) : ℂ) + ((0 : GaussianInt) : ℂ) * _ = 0
    rw [GaussianInt.toComplex_zero, zero_mul, add_zero]
  map_add' x y := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
    ring
  map_mul' x y := by
    have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero,
      map_add, map_mul, map_ofNat]
    linear_combination (-(x.im : ℂ) * (y.im : ℂ)) * hs

@[simp] theorem complexEmbedding_apply (z : GaussianSqrtTwo) :
    complexEmbedding z = (z.re : ℂ) + (z.im : ℂ) * (Real.sqrt 2 : ℝ) := rfl

def complexConjugate : GaussianSqrtTwo →+* ℂ :=
  complexEmbedding.comp gaussianConjugation.toRingHom

@[simp] theorem complexConjugate_apply (z : GaussianSqrtTwo) :
    complexConjugate z = (z.re : ℂ) - (z.im : ℂ) * (Real.sqrt 2 : ℝ) := by
  simp [complexConjugate, gaussianConjugation, sub_eq_add_neg]

theorem complexEmbedding_injective : Function.Injective complexEmbedding := by
  apply (injective_iff_map_eq_zero _).2
  intro z hz
  have hr : realEmbedding (⟨z.re.re, z.im.re⟩ : IntSqrtTwo) = 0 := by
    simpa [Complex.mul_re] using congrArg Complex.re hz
  have hi : realEmbedding (⟨z.re.im, z.im.im⟩ : IntSqrtTwo) = 0 := by
    simpa [Complex.mul_im] using congrArg Complex.im hz
  rw [← map_zero realEmbedding] at hr hi
  have er := realEmbedding_injective hr
  have ei := realEmbedding_injective hi
  exact QuadraticAlgebra.ext
    (Zsqrtd.ext (congrArg (fun a : IntSqrtTwo => a.re) er) (congrArg (fun a : IntSqrtTwo => a.re) ei))
    (Zsqrtd.ext (congrArg (fun a : IntSqrtTwo => a.im) er) (congrArg (fun a : IntSqrtTwo => a.im) ei))

theorem complexConjugate_injective : Function.Injective complexConjugate :=
  complexEmbedding_injective.comp gaussianConjugation.injective

/-- The relative norm to the Gaussian integers. -/
def gaussianNorm (z : GaussianSqrtTwo) : GaussianInt := QuadraticAlgebra.norm z

theorem complexEmbedding_mul_conjugate (z : GaussianSqrtTwo) :
    complexEmbedding z * complexConjugate z = (gaussianNorm z : ℂ) := by
  change complexEmbedding z * complexEmbedding (star z) = _
  rw [← map_mul, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  simp [gaussianNorm]

theorem one_le_norm_mul_conjugate {z : GaussianSqrtTwo} (hz : z ≠ 0) :
    1 ≤ ‖complexEmbedding z‖ * ‖complexConjugate z‖ := by
  have he : complexEmbedding z ≠ 0 := fun h => hz (complexEmbedding_injective (h.trans
    (map_zero complexEmbedding).symm))
  have hc : complexConjugate z ≠ 0 := fun h => hz (complexConjugate_injective (h.trans
    (map_zero complexConjugate).symm))
  have hn : gaussianNorm z ≠ 0 := by
    intro h
    apply mul_ne_zero he hc
    rw [complexEmbedding_mul_conjugate, h, GaussianInt.toComplex_zero]
  have hsq : (1 : ℝ) ≤ Complex.normSq (gaussianNorm z : ℂ) := by
    rw [← GaussianInt.intCast_real_norm]
    exact_mod_cast (Int.add_one_le_of_lt (GaussianInt.norm_pos.2 hn))
  rw [← norm_mul, complexEmbedding_mul_conjugate, ← Complex.sq_norm] at *
  nlinarith [norm_nonneg ((gaussianNorm z : GaussianInt) : ℂ)]

/-- Include real quadratic integers in the Gaussian quadratic order. -/
def includeReal : IntSqrtTwo →+* GaussianSqrtTwo where
  toFun z := ⟨(z.re : GaussianInt), (z.im : GaussianInt)⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := by apply QuadraticAlgebra.ext <;> simp
  map_mul' x y := by apply QuadraticAlgebra.ext <;> simp

private theorem gaussian_cast_int (n : ℤ) : ((n : GaussianInt) : ℂ) = (n : ℂ) :=
  map_intCast GaussianInt.toComplex n

@[simp] theorem complexEmbedding_includeReal (z : IntSqrtTwo) :
    complexEmbedding (includeReal z) = (realEmbedding z : ℂ) := by
  rw [complexEmbedding_apply, realEmbedding_apply]
  change ((z.re : GaussianInt) : ℂ) + ((z.im : GaussianInt) : ℂ) * _ = _
  push_cast
  rw [gaussian_cast_int, gaussian_cast_int]

@[simp] theorem complexConjugate_includeReal (z : IntSqrtTwo) :
    complexConjugate (includeReal z) = (realConjugate z : ℂ) := by
  rw [complexConjugate_apply, realConjugate_apply]
  change ((z.re : GaussianInt) : ℂ) - ((z.im : GaussianInt) : ℂ) * _ = _
  push_cast
  rw [gaussian_cast_int, gaussian_cast_int]

end LemniscateDyadic.Quadratic
