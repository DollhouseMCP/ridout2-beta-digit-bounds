import LemniscateDyadic.GaussianProfiles
import Mathlib.RingTheory.EuclideanDomain

noncomputable section

namespace LemniscateDyadic.GaussianProof

open QuadraticPi

private theorem omega_ne_gaussian_ratio (p q : GaussianInt) :
    (Lemniscate.Omega : ℂ) ≠ (p : ℂ) / (q : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.div_re, ← GaussianInt.intCast_real_norm, ← add_div,
    ← GaussianInt.intCast_re, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im, ← GaussianInt.intCast_im,
    ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add] at hre
  exact Omega_irrational.ne_rational (p.re * q.re + p.im * q.im) q.norm hre

private def gaussianBox (K : ℤ) : Finset GaussianInt :=
  ((Finset.Icc (-K) K).product (Finset.Icc (-K) K)).map
    ⟨fun u => ⟨u.1, u.2⟩, fun _ _ h => Prod.ext (congrArg Zsqrtd.re h) (congrArg Zsqrtd.im h)⟩

private theorem mem_gaussianBox {z : GaussianInt} {K : ℤ} (h : modulus z ≤ (K : ℝ)) :
    z ∈ gaussianBox K := by
  have hre : |z.re| ≤ K := by
    apply (Int.cast_le (R := ℝ)).mp
    rw [Int.cast_abs, GaussianInt.intCast_re]
    exact (Complex.abs_re_le_norm _).trans h
  have him : |z.im| ≤ K := by
    apply (Int.cast_le (R := ℝ)).mp
    rw [Int.cast_abs, GaussianInt.intCast_im]
    exact (Complex.abs_im_le_norm _).trans h
  exact Finset.mem_map.mpr ⟨(z.re, z.im),
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hre), Finset.mem_Icc.mpr (abs_le.mp him)⟩,
    by cases z; rfl⟩

set_option maxHeartbeats 500000 in
theorem bounded_height_gap (Q : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p q : GaussianInt, q ≠ 0 → modulus q < Q → δ ≤ approximationError p q := by
  classical
  let C := ⌈(Lemniscate.Omega + 1) * Q⌉
  let B := ⌈Q⌉
  let candidates := insert (0, 0) ((gaussianBox C).product (gaussianBox B))
  let err (a : GaussianInt × GaussianInt) := approximationError a.1 a.2
  have herr (a : GaussianInt × GaussianInt) : 0 < err a :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (omega_ne_gaussian_ratio a.1 a.2))
  obtain ⟨u, _, hmin⟩ := Finset.exists_min_image candidates err ⟨(0, 0), Finset.mem_insert_self _ _⟩
  refine ⟨min 1 (err u), lt_min zero_lt_one (herr u), fun p q hq hQ => ?_⟩
  by_cases hsmall : approximationError p q ≤ 1
  · have hqpos := norm_pos_iff.mpr (GaussianInt.toComplex_eq_zero.not.mpr hq)
    have htriangle := norm_sub_norm_le ((p : ℂ) / (q : ℂ)) (Lemniscate.Omega : ℂ)
    rw [norm_omega, norm_div, norm_sub_rev] at htriangle
    change modulus p / modulus q - Lemniscate.Omega ≤ approximationError p q at htriangle
    have hp' : modulus p ≤ (Lemniscate.Omega + 1) * modulus q :=
      (div_le_iff₀ hqpos).mp (by linarith only [hsmall, htriangle])
    have hpC : modulus p ≤ (C : ℝ) := hp'.trans
      ((mul_le_mul_of_nonneg_left hQ.le (by linarith [Lemniscate.Omega_pos])).trans (Int.le_ceil _))
    have hqB : modulus q ≤ (B : ℝ) := hQ.le.trans (Int.le_ceil _)
    have hpq : (p, q) ∈ (gaussianBox C).product (gaussianBox B) :=
      Finset.mem_product.mpr ⟨mem_gaussianBox hpC, mem_gaussianBox hqB⟩
    have hmem : (p, q) ∈ candidates := Finset.mem_insert_of_mem hpq
    exact (min_le_right 1 (err u)).trans (hmin (p, q) hmem)
  · exact (min_le_left _ _).trans (le_of_not_ge hsmall)

theorem reduce_fraction (p q : GaussianInt) (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ g p' q' : GaussianInt, g ≠ 0 ∧ p' ≠ 0 ∧ q' ≠ 0 ∧ IsCoprime p' q' ∧
      p = g * p' ∧ q = g * q' ∧ (p : ℂ) / (q : ℂ) = (p' : ℂ) / (q' : ℂ) := by
  classical
  let _ : GCDMonoid GaussianInt := EuclideanDomain.gcdMonoid _
  let g := GCDMonoid.gcd p q
  have hg : g ≠ 0 := gcd_ne_zero_of_right hq
  let p' := p / g
  let q' := q / g
  have hp' : p' ≠ 0 := left_div_gcd_ne_zero hp
  have hq' : q' ≠ 0 := right_div_gcd_ne_zero hq
  have hP : p = g * p' := (EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left p q)).symm
  have hQ : q = g * q' := (EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right p q)).symm
  refine ⟨g, p', q', hg, hp', hq', isCoprime_div_gcd_div_gcd hq, hP, hQ, ?_⟩
  rw [hP, hQ, GaussianInt.toComplex_mul, GaussianInt.toComplex_mul,
    mul_div_mul_left _ _ (GaussianInt.toComplex_eq_zero.not.mpr hg)]

private theorem reduction_multiplier_le {S : Finset GaussianInt} (hS : GaussianPrimeSet S)
    (ε : ℝ) (hε : 0 ≤ ε) {g : GaussianInt} (hg : g ≠ 0) :
    modulus (gaussianSmoothPart S g) ^ 2 * modulus g ^ (-(2 + ε)) ≤ modulus g ^ (-ε) ∧
      modulus g ^ (-ε) ≤ 1 := by
  have hg1 := modulus_one_le hg
  have hgp := zero_lt_one.trans_le hg1
  refine ⟨?_, Real.rpow_le_one_of_one_le_of_nonpos hg1 (neg_nonpos.mpr hε)⟩
  calc
    _ ≤ modulus g ^ 2 * modulus g ^ (-(2 + ε)) := by
      gcongr
      exact modulus_dvd_le (smoothPart_dvd hS g) hg
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hgp]
      congr 1
      norm_num

theorem reduction_weight_le {S : Finset GaussianInt} (hS : GaussianPrimeSet S)
    (ε : ℝ) (hε : 0 ≤ ε) {g p q : GaussianInt} (hg : g ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) :
    ridoutWeight S ε (g * p) (g * q) ≤ ridoutWeight S ε p q := by
  have hfactor := reduction_multiplier_le hS ε hε hg
  simp only [ridoutWeight, smoothPart_mul hS hg hp, smoothPart_mul hS hg hq, modulus,
    GaussianInt.toComplex_mul, norm_mul, Real.mul_rpow (norm_nonneg (g : ℂ)) (norm_nonneg (q : ℂ))]
  calc
    _ = (modulus (gaussianSmoothPart S g) ^ 2 * modulus g ^ (-(2 + ε))) *
        ridoutWeight S ε p q := by unfold ridoutWeight; ring
    _ ≤ ridoutWeight S ε p q :=
      mul_le_of_le_one_left (by unfold ridoutWeight; positivity) (hfactor.1.trans hfactor.2)

end LemniscateDyadic.GaussianProof
