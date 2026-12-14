import LemniscateDyadic.QuadraticHeight
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Int.Basic

/-! The projective height equals the Mahler measure of the primitive
relative characteristic polynomial. For a rational point this polynomial
is a square, which accounts for the square of its rational height.
In the product over places, coprimality makes every finite-place maximum
of the two coordinates equal to one. The product formula cancels the
denominator, leaving these two real maxima. The primitive polynomial
calculation below gives the same normalization by Mahler measure. -/

noncomputable section

namespace LemniscateDyadic.Quadratic

open Polynomial

/-- Integral relative characteristic polynomial of a projective pair,
before division by its integer content. -/
def normPolynomial (x y : IntSqrtTwo) : ℤ[X] :=
  C y.norm * X ^ 2 - C (x * star y + star x * y).re * X + C x.norm

private theorem cross_intCast (x y : IntSqrtTwo) :
    ((x * star y + star x * y).re : IntSqrtTwo) = x * star y + star x * y := by
  apply Zsqrtd.ext
  · rfl
  · simp
    ring

theorem map_normPolynomial {F : Type*} [CommRing F] (f : IntSqrtTwo →+* F)
    (x y : IntSqrtTwo) :
    (normPolynomial x y).map (Int.castRingHom F) =
      (C (f y) * X - C (f x)) * (C (f (star y)) * X - C (f (star x))) := by
  simp only [normPolynomial, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
  change C (y.norm : F) * X ^ 2 - C ((x * star y + star x * y).re : F) * X +
      C (x.norm : F) = _
  rw [← map_intCast f y.norm, ← map_intCast f x.norm, ← map_intCast f
    (x * star y + star x * y).re, Zsqrtd.norm_eq_mul_conj, Zsqrtd.norm_eq_mul_conj,
    cross_intCast]
  simp only [map_add, map_mul]
  ring

/-- A prime in the content would give a common zero of the two projective
coordinates in the algebraic closure of its residue field. -/
theorem normPolynomial_isPrimitive {x y : IntSqrtTwo} (h : IsCoprime x y) :
    (normPolynomial x y).IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro a ha
  by_contra hunit
  obtain ⟨p, hp, hpa⟩ := Int.exists_prime_and_dvd (fun h₁ =>
    hunit (Int.isUnit_iff_natAbs_eq.mpr h₁))
  have hp' : Nat.Prime p.natAbs := Int.prime_iff_natAbs_prime.mp hp
  let : Fact (Nat.Prime p.natAbs) := ⟨hp'⟩
  let K := ZMod p.natAbs
  let F := AlgebraicClosure K
  have hpa' : (p.natAbs : ℤ) ∣ a := by
    rw [Int.natCast_natAbs, abs_dvd]
    exact hpa
  have haK : (a : K) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a _).mpr hpa'
  have haF : (a : F) = 0 := by
    rw [← map_intCast (algebraMap K F), haK, map_zero]
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (2 : F) (by norm_num : 0 < (2 : ℕ))
  let f : IntSqrtTwo →+* F := Zsqrtd.lift ⟨r, by simpa [pow_two] using hr⟩
  obtain ⟨Q, hQ⟩ := ha
  have hz : (normPolynomial x y).map (Int.castRingHom F) = 0 := by
    rw [hQ, Polynomial.map_mul, Polynomial.map_C]
    change C (a : F) * _ = _
    rw [haF, map_zero, zero_mul]
  rw [map_normPolynomial f] at hz
  have hn (g : IntSqrtTwo →+* F) : C (g y) * X - C (g x) ≠ 0 := by
    intro hz
    have hy := congrArg (fun P : F[X] => P.coeff 1) hz
    have hx := congrArg (fun P : F[X] => P.coeff 0) hz
    simp at hy hx
    obtain ⟨u, v, huv⟩ := h
    have hh := congrArg g huv
    exact (one_ne_zero : (1 : F) ≠ 0) (by simpa [hy, hx] using hh.symm)
  let g : IntSqrtTwo →+* F :=
    { toFun := fun a => f (star a)
      map_one' := by simp
      map_zero' := by simp
      map_mul' a b := by rw [star_mul, map_mul, mul_comm]
      map_add' a b := by rw [star_add, map_add] }
  exact mul_ne_zero (hn f) (hn g) hz

/-- The Mahler measure of the written norm polynomial, including the
rational case where both real roots coincide. -/
theorem coordinateHeight_eq_mahlerMeasure {x y : IntSqrtTwo} (hy : y ≠ 0) :
    coordinateHeight x y =
      ((normPolynomial x y).map (Int.castRingHom ℂ)).mahlerMeasure := by
  let f := Complex.ofRealHom.comp realEmbedding
  have hf (a : IntSqrtTwo) : f a = (realEmbedding a : ℂ) := rfl
  have hfc (a : IntSqrtTwo) : f (star a) = (realConjugate a : ℂ) := rfl
  have he : f y ≠ 0 := by
    rw [hf, Complex.ofReal_ne_zero]
    exact fun h => hy (realEmbedding_injective (h.trans (map_zero realEmbedding).symm))
  have hc : f (star y) ≠ 0 := by
    rw [hfc, Complex.ofReal_ne_zero]
    exact fun h => hy (realConjugate_injective (h.trans (map_zero realConjugate).symm))
  rw [map_normPolynomial f, Polynomial.mahlerMeasure_mul]
  simp only [sub_eq_add_neg, ← map_neg, Polynomial.mahlerMeasure_C_mul_X_add_C he,
    Polynomial.mahlerMeasure_C_mul_X_add_C hc]
  simp only [map_neg, norm_neg, hfc]
  simp only [hf, Complex.norm_real, Real.norm_eq_abs, coordinateHeight, max_comm]

/-- Every input pair with nonzero denominator represents the point in
coprime coordinates and has the Mahler measure of its primitive relative
characteristic polynomial. -/
theorem relativeHeight_eq_primitive_mahlerMeasure (x y : IntSqrtTwo) (hy : y ≠ 0) :
    ∃ a b : IntSqrtTwo, b ≠ 0 ∧ quotientValue a b = quotientValue x y ∧
      (normPolynomial a b).IsPrimitive ∧ relativeHeight x y =
        ((normPolynomial a b).map (Int.castRingHom ℂ)).mahlerMeasure := by
  obtain ⟨a, b, hb, hab, hv, hh⟩ := exists_coprime_pair x y hy
  exact ⟨a, b, hb, hv.symm, normPolynomial_isPrimitive hab,
    hh.trans (coordinateHeight_eq_mahlerMeasure hb)⟩

end LemniscateDyadic.Quadratic
