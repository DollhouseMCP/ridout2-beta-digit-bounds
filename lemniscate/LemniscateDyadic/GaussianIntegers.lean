import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

noncomputable section

namespace LemniscateDyadic

open scoped BigOperators

/-- The two conjugate Gaussian factors of five. -/
def gaussianTwoAddI : GaussianInt := ⟨2, 1⟩
def gaussianTwoSubI : GaussianInt := ⟨2, -1⟩

/-- A finite set represented by one Gaussian prime from each associate class. -/
def GaussianPrimeSet (S : Finset GaussianInt) : Prop :=
  (∀ p ∈ S, Prime p) ∧ (∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ Associated p q)

def gaussianSmoothPart (S : Finset GaussianInt) (z : GaussianInt) : GaussianInt :=
  ∏ p ∈ S, p ^ multiplicity p z

namespace GaussianProof

theorem modulus_one_le {z : GaussianInt} (hz : z ≠ 0) : 1 ≤ ‖(z : ℂ)‖ := by
  have hn : (1 : ℤ) ≤ z.norm := GaussianInt.norm_pos.mpr hz
  have hn' : (1 : ℝ) ≤ (z.norm : ℝ) := by exact_mod_cast hn
  rw [GaussianInt.intCast_real_norm, ← Complex.sq_norm] at hn'
  nlinarith [norm_nonneg (z : ℂ)]

theorem modulus_eq_one_of_unit {z : GaussianInt} (hz : IsUnit z) : ‖(z : ℂ)‖ = 1 := by
  have h : z.norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0) z).mpr hz
  have hn : (z.norm : ℝ) = 1 := by exact_mod_cast h
  rw [GaussianInt.intCast_real_norm, ← Complex.sq_norm] at hn
  nlinarith [norm_nonneg (z : ℂ)]

theorem modulus_one_lt_of_prime {p : GaussianInt} (hp : Prime p) : 1 < ‖(p : ℂ)‖ := by
  have h₀ := modulus_one_le hp.ne_zero
  refine lt_of_le_of_ne h₀ (fun he => hp.not_isUnit ?_)
  apply (Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0) p).mp
  have h : (p.norm : ℝ) = 1 := by
    rw [GaussianInt.intCast_real_norm, ← Complex.sq_norm, ← he]
    norm_num
  exact_mod_cast h

private theorem prime_of_norm_five (p : GaussianInt) (hn : p.norm = 5) : Prime p := by
  apply irreducible_iff_prime.mp
  rw [irreducible_iff]
  refine ⟨fun h => ?_, fun a b hab => ?_⟩
  · have hh := (Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0) p).2 h
    omega
  · have hmul : a.norm * b.norm = 5 := by rw [← Zsqrtd.norm_mul, ← hab, hn]
    have hmul' : a.norm.natAbs * b.norm.natAbs = 5 := by
      simpa [Int.natAbs_mul] using congrArg Int.natAbs hmul
    have ha : a.norm.natAbs = 1 ∨ a.norm.natAbs = 5 :=
      (Nat.dvd_prime (by decide : Nat.Prime 5)).mp ⟨b.norm.natAbs, hmul'.symm⟩
    rcases ha with ha | ha
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha)
    · have hb : b.norm.natAbs = 1 := by
        rw [ha] at hmul'
        omega
      exact Or.inr (Zsqrtd.norm_eq_one_iff.mp hb)

theorem twoAddI_prime : Prime gaussianTwoAddI := prime_of_norm_five _ (by decide)
theorem twoSubI_prime : Prime gaussianTwoSubI := prime_of_norm_five _ (by decide)

theorem twoAddI_modulus : ‖(gaussianTwoAddI : ℂ)‖ = Real.sqrt 5 := by
  rw [Complex.norm_def, ← GaussianInt.intCast_real_norm]
  norm_num [gaussianTwoAddI, Zsqrtd.norm]

theorem prime_power_product_dvd (S : Finset GaussianInt) (e : GaussianInt → ℕ)
    (z : GaussianInt) (hS : ∀ p ∈ S, Prime p)
    (hassoc : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ Associated p q)
    (hdvd : ∀ p ∈ S, p ^ e p ∣ z) : (∏ p ∈ S, p ^ e p) ∣ z := by
  apply Finset.prod_dvd_of_coprime _ hdvd
  intro p hp q hq hne
  have hpd : ¬ p ∣ q := fun hd => hassoc p hp q hq hne
    ((hS p hp).irreducible.associated_of_dvd (hS q hq).irreducible hd)
  exact (not_not.mp ((hS p hp).irreducible.dvd_iff_not_isCoprime.not.mp hpd)).pow

theorem modulus_dvd_le {a b : GaussianInt} (hab : a ∣ b) (hb : b ≠ 0) :
    ‖(a : ℂ)‖ ≤ ‖(b : ℂ)‖ := by
  obtain ⟨c, rfl⟩ := hab
  have hc : c ≠ 0 := right_ne_zero_of_mul hb
  rw [GaussianInt.toComplex_mul, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) (modulus_one_le hc)

theorem smoothPart_dvd {S : Finset GaussianInt} (hS : GaussianPrimeSet S) (z : GaussianInt) :
    gaussianSmoothPart S z ∣ z :=
  prime_power_product_dvd S (fun p => multiplicity p z) z hS.1
    hS.2 (fun p _ => pow_multiplicity_dvd p z)

theorem smoothPart_ne_zero {S : Finset GaussianInt} (hS : GaussianPrimeSet S)
    {z : GaussianInt} (hz : z ≠ 0) : gaussianSmoothPart S z ≠ 0 :=
  ne_zero_of_dvd_ne_zero hz (smoothPart_dvd hS z)

theorem smoothPart_mul {S : Finset GaussianInt} (hS : GaussianPrimeSet S)
    {a b : GaussianInt} (ha : a ≠ 0) (hb : b ≠ 0) :
    gaussianSmoothPart S (a * b) = gaussianSmoothPart S a * gaussianSmoothPart S b := by
  unfold gaussianSmoothPart
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [multiplicity_mul (hS.1 p hp)
    (FiniteMultiplicity.of_prime_left (hS.1 p hp) (mul_ne_zero ha hb)), pow_add]

def valuationWeight (p z : GaussianInt) : ℝ :=
  (multiplicity p z : ℝ) * Real.log ‖(p : ℂ)‖

theorem valuationWeight_nonneg {p z : GaussianInt} (hp : Prime p) :
    0 ≤ valuationWeight p z :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (modulus_one_le hp.ne_zero))

theorem log_smoothPart {S : Finset GaussianInt} (hS : GaussianPrimeSet S) (z : GaussianInt) :
    Real.log ‖(gaussianSmoothPart S z : ℂ)‖ = ∑ p ∈ S, valuationWeight p z := by
  change Real.log ‖GaussianInt.toComplex (∏ p ∈ S, p ^ multiplicity p z)‖ = _
  rw [map_prod, norm_prod, Real.log_prod]
  · simp only [valuationWeight, GaussianInt.toComplex.map_pow, norm_pow, Real.log_pow]
  · intro p hp
    exact norm_ne_zero_iff.mpr (GaussianInt.toComplex_eq_zero.not.mpr (pow_ne_zero _ (hS.1 p hp).ne_zero))

end GaussianProof
end LemniscateDyadic
