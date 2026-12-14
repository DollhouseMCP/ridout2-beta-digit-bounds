import LemniscateDyadic.GaussianRidout

noncomputable section

namespace LemniscateDyadic

open Filter Set MeasureTheory QuadraticPi
open GaussianProof
open scoped Topology

private theorem norm_mul_sub (x y z : ℂ) (hy : y ≠ 0) :
    ‖x * y - z‖ = ‖y‖ * ‖x - z / y‖ := by
  rw [← norm_mul]
  congr 1
  rw [mul_sub, mul_div_cancel₀ _ hy, mul_comm y x]

private theorem gaussian_round (z : ℂ) : ∃ p : GaussianInt, ‖z - (p : ℂ)‖ < 1 := by
  let p : GaussianInt := ⟨round z.re, round z.im⟩
  have hr : |(z - (p : ℂ)).re| ≤ 1 / 2 := by
    rw [Complex.sub_re, ← GaussianInt.intCast_re]
    exact abs_sub_round z.re
  have hi : |(z - (p : ℂ)).im| ≤ 1 / 2 := by
    rw [Complex.sub_im, ← GaussianInt.intCast_im]
    exact abs_sub_round z.im
  refine ⟨p, (Complex.norm_le_sqrt_two_mul_max _).trans_lt ?_⟩
  have hs : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  exact (mul_le_mul_of_nonneg_left (max_le hr hi) (Real.sqrt_nonneg 2)).trans_lt (by linarith)

private theorem gaussian_base_exponent (x : ℂ) (base : GaussianInt) (hb : 1 < modulus base)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : GaussianInt,
      modulus base ^ (-(1 + ε) * (n : ℝ)) < ‖x - (p : ℂ) / (base : ℂ) ^ n‖) :
    sSup {ν : ℝ | 0 < ν ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : GaussianInt,
      ‖x - (p : ℂ) / (base : ℂ) ^ n‖ < modulus base ^ (-(n : ℝ) * ν)} = (1 : ℝ) := by
  let S : Set ℝ := {ν | 0 < ν ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : GaussianInt,
    ‖x - (p : ℂ) / (base : ℂ) ^ n‖ < modulus base ^ (-(n : ℝ) * ν)}
  have hb0 := zero_lt_one.trans hb
  have hc : (base : ℂ) ≠ 0 := norm_pos_iff.mp hb0
  have hS : (1 : ℝ) ∈ S := by
    refine ⟨zero_lt_one, fun N => ⟨N, le_rfl, ?_⟩⟩
    obtain ⟨p, hp⟩ := gaussian_round (x * (base : ℂ) ^ N)
    rw [norm_mul_sub _ _ _ (pow_ne_zero _ hc), norm_pow] at hp
    refine ⟨p, ?_⟩
    rw [mul_one, Real.rpow_neg hb0.le, Real.rpow_natCast, ← one_div, lt_div_iff₀ (pow_pos hb0 _)]
    simpa only [mul_comm] using hp
  have hupper : (1 : ℝ) ∈ upperBounds S := by
    intro ν hν
    by_contra! hν'
    obtain ⟨N, hN⟩ := h (ν - 1) (by linarith)
    obtain ⟨n, hn, p, hp⟩ := hν.2 N
    have hc := hN n hn p
    rw [show -(1 + (ν - 1)) * (n : ℝ) = -(n : ℝ) * ν by ring] at hc
    exact (not_lt_of_ge hc.le) hp
  exact le_antisymm (csSup_le ⟨1, hS⟩ hupper) (le_csSup ⟨1, hupper⟩ hS)

theorem omega_gaussian_base_irrationality_exponent
    (base : GaussianInt) (hb : 1 < ‖(base : ℂ)‖) :
    sSup {ν : ℝ | 0 < ν ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : GaussianInt,
      ‖((2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) : ℝ) : ℂ) -
        (p : ℂ) / (base : ℂ) ^ n‖ < ‖(base : ℂ)‖ ^ (-(n : ℝ) * ν)} = (1 : ℝ) :=
  gaussian_base_exponent (Lemniscate.Omega : ℂ) base hb (omega_gaussian_pure_base base hb)

private theorem geometric_small_power (b ε : ℝ) (hb : 1 < b) (hε : 0 < ε) {c : ℝ}
    (hc : 0 < c) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → b ^ (-ε * (n : ℝ)) < c := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have ht : Tendsto (fun n : ℕ => b ^ (-ε * (n : ℝ))) atTop (𝓝 0) := by
    simp_rw [Real.rpow_mul hb0.le, Real.rpow_natCast]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hb0.le _)
      (Real.rpow_lt_one_of_one_lt_of_neg hb (neg_lt_zero.mpr hε))
  exact eventually_atTop.mp (ht.eventually (Iio_mem_nhds hc))

theorem omega_lucas_pair_nonapprox (base : GaussianInt) (hb : 1 < ‖(base : ℂ)‖)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a b : ℤ,
      ‖(base : ℂ)‖ ^ (-ε * (n : ℝ)) <
        max |(2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) * ((base ^ n).re : ℝ) - (a : ℝ)|
          |(2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) * ((base ^ n).im : ℝ) - (b : ℝ)| := by
  have hb0 := zero_lt_one.trans hb
  have hc : (base : ℂ) ≠ 0 := norm_pos_iff.mp hb0
  obtain ⟨N₀, hN₀⟩ := omega_gaussian_pure_base base hb (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := geometric_small_power (modulus base) (ε / 2) hb (half_pos hε)
    (inv_pos.mpr (by positivity : 0 < Real.sqrt 2))
  refine ⟨max N₀ N₁, fun n hn a b => ?_⟩
  let p : GaussianInt := ⟨a, b⟩
  let z := (Lemniscate.Omega : ℂ) * (base : ℂ) ^ n - (p : ℂ)
  let E := modulus base ^ (-(ε / 2) * (n : ℝ))
  have hE := hN₁ n ((le_max_right _ _).trans hn)
  have hEpos : 0 < E := Real.rpow_pos_of_pos hb0 _
  have hpow : modulus base ^ (-(1 + ε / 2) * (n : ℝ)) <
      ‖(Lemniscate.Omega : ℂ) - (p : ℂ) / (base : ℂ) ^ n‖ :=
    hN₀ n ((le_max_left _ _).trans hn) p
  have hnorm : E < ‖z‖ := by
    rw [show ‖z‖ = modulus base ^ n * ‖(Lemniscate.Omega : ℂ) - (p : ℂ) / (base : ℂ) ^ n‖ by
      dsimp only [z]
      rw [norm_mul_sub _ _ _ (pow_ne_zero _ hc), norm_pow]]
    have h := mul_lt_mul_of_pos_left hpow (pow_pos hb0 n)
    rw [← Real.rpow_natCast (modulus base) n, ← Real.rpow_add hb0,
      show (n : ℝ) + -(1 + ε / 2) * (n : ℝ) = -(ε / 2) * (n : ℝ) by ring] at h
    simpa only [E, Real.rpow_natCast] using h
  have hmax : E < Real.sqrt 2 * max |z.re| |z.im| :=
    hnorm.trans_le (Complex.norm_le_sqrt_two_mul_max z)
  have hs : 0 < Real.sqrt 2 := by positivity
  have hsmall : Real.sqrt 2 * E < 1 := by
    have h := mul_lt_mul_of_pos_left hE hs
    rwa [mul_inv_cancel₀ hs.ne'] at h
  have hEE : modulus base ^ (-ε * (n : ℝ)) = E * E := by
    dsimp only [E]
    rw [← Real.rpow_add hb0]
    congr 1
    ring
  have hresult : modulus base ^ (-ε * (n : ℝ)) < max |z.re| |z.im| := by
    rw [hEE, ← mul_lt_mul_iff_right₀ hs]
    have hh : Real.sqrt 2 * (E * E) ≤ E := by
      calc
        _ = E * (Real.sqrt 2 * E) := by ring
        _ ≤ E := mul_le_of_le_one_right hEpos.le hsmall.le
    exact hh.trans_lt hmax
  have hpown : (base : ℂ) ^ n = ((base ^ n : GaussianInt) : ℂ) :=
    (GaussianInt.toComplex.map_pow base n).symm
  change modulus base ^ (-ε * (n : ℝ)) <
    max |Lemniscate.Omega * ((base ^ n).re : ℝ) - (a : ℝ)|
      |Lemniscate.Omega * ((base ^ n).im : ℝ) - (b : ℝ)|
  simpa only [z, p, hpown, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, GaussianInt.re_toComplex,
    GaussianInt.im_toComplex, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im] using hresult

theorem omega_lucas_pair_2_add_I_nonapprox (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a b : ℤ,
      (5 : ℝ) ^ (-ε * (n : ℝ) / 2) <
        max |(2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) * ((gaussianTwoAddI ^ n).re : ℝ) - (a : ℝ)|
          |(2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) * ((gaussianTwoAddI ^ n).im : ℝ) - (b : ℝ)| := by
  obtain ⟨N, hN⟩ := omega_lucas_pair_nonapprox gaussianTwoAddI (modulus_one_lt_of_prime twoAddI_prime) ε hε
  refine ⟨N, fun n hn a b => ?_⟩
  have h := hN n hn a b
  rw [twoAddI_modulus, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5),
    show (1 / 2 : ℝ) * (-ε * (n : ℝ)) = -ε * (n : ℝ) / 2 by ring] at h
  exact h

private theorem scale_ratio (x : ℂ) (r s p q : GaussianInt)
    (hr : r ≠ 0) (hs : s ≠ 0) (hq : q ≠ 0) :
    ‖((r : ℂ) / (s : ℂ)) * x - (p : ℂ) / (q : ℂ)‖ =
      ‖(r : ℂ) / (s : ℂ)‖ * ‖x - ((s * p : GaussianInt) : ℂ) / ((r * q : GaussianInt) : ℂ)‖ := by
  rw [← norm_mul]
  congr 1
  rw [GaussianInt.toComplex_mul, GaussianInt.toComplex_mul]
  field_simp [GaussianInt.toComplex_eq_zero.not.mpr hr, GaussianInt.toComplex_eq_zero.not.mpr hs,
    GaussianInt.toComplex_eq_zero.not.mpr hq]

theorem omega_gaussian_multiple_twosided_ridout
    (r s : GaussianInt) (hr : r ≠ 0) (hs : s ≠ 0)
    (S : Finset GaussianInt) (hS : GaussianPrimeSet S) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℝ, 2 ≤ Q ∧ ∀ p q : GaussianInt, Q ≤ ‖(q : ℂ)‖ → p ≠ 0 →
      ‖(gaussianSmoothPart S p : ℂ)‖ * ‖(gaussianSmoothPart S q : ℂ)‖ * ‖(q : ℂ)‖ ^ (-(2 + ε)) <
        ‖((r : ℂ) / (s : ℂ)) *
          ((2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) : ℝ) : ℂ) - (p : ℂ) / (q : ℂ)‖ := by
  let α := (r : ℂ) / (s : ℂ)
  have hα : 0 < ‖α‖ := norm_pos_iff.mpr (div_ne_zero
    (GaussianInt.toComplex_eq_zero.not.mpr hr) (GaussianInt.toComplex_eq_zero.not.mpr hs))
  have hr₁ := modulus_one_le hr
  have hrp := zero_lt_one.trans_le hr₁
  let η := ε / 2
  have hη : 0 < η := half_pos hε
  let C := ‖α‖ * modulus r ^ (-(2 + η))
  have hC : 0 < C := mul_pos hα (Real.rpow_pos_of_pos hrp _)
  obtain ⟨Q₀, hQ₀, hbound⟩ := omega_gaussian_twosided_ridout_nonzero S hS η hη
  obtain ⟨Q₁, hsmall⟩ := eventual_small_power hη hC
  refine ⟨max Q₀ Q₁, hQ₀.trans (le_max_left _ _), fun p q hq hp => ?_⟩
  have hq₂ := hQ₀.trans ((le_max_left _ _).trans hq)
  have hq₀ := large_height_nonzero hq₂
  have hqp : 0 < modulus q := lt_of_lt_of_le (by norm_num) hq₂
  have hheight : Q₀ ≤ modulus (r * q) := by
    change Q₀ ≤ ‖((r * q : GaussianInt) : ℂ)‖
    rw [GaussianInt.toComplex_mul, norm_mul]
    exact ((le_max_left _ _).trans hq).trans (le_mul_of_one_le_left hqp.le hr₁)
  have h := hbound (s * p) (r * q) hheight (mul_ne_zero hs hp)
  change ridoutWeight S ε p q < ‖α * (Lemniscate.Omega : ℂ) - (p : ℂ) / (q : ℂ)‖
  rw [scale_ratio _ r s p q hr hs hq₀]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left h hα)
  have hsp := modulus_one_le (smoothPart_ne_zero hS hs)
  have hsr := modulus_one_le (smoothPart_ne_zero hS hr)
  have hsmooth (a b : GaussianInt) (ha : a ≠ 0) (hb : b ≠ 0) :
      modulus (gaussianSmoothPart S (a * b)) =
        modulus (gaussianSmoothPart S a) * modulus (gaussianSmoothPart S b) := by
    change ‖(gaussianSmoothPart S (a * b) : ℂ)‖ = _
    rw [GaussianProof.smoothPart_mul hS ha hb, GaussianInt.toComplex_mul, norm_mul]
  have hscale : modulus (r * q) ^ (-(2 + η)) = modulus r ^ (-(2 + η)) * modulus q ^ (-(2 + η)) := by
    change ‖((r * q : GaussianInt) : ℂ)‖ ^ _ = _
    rw [GaussianInt.toComplex_mul, norm_mul, Real.mul_rpow hrp.le hqp.le]
  have he : modulus q ^ (-(2 + ε)) =
      modulus q ^ (-(2 + η)) * modulus q ^ (-η) := by
    rw [← Real.rpow_add hqp]
    congr 1
    dsimp [η]
    ring
  change ridoutWeight S ε p q ≤ ‖α‖ * ridoutWeight S η (s * p) (r * q)
  unfold ridoutWeight
  rw [he, hsmooth s p hs hp, hsmooth r q hr hq₀, hscale]
  calc
    _ ≤ modulus (gaussianSmoothPart S p) * modulus (gaussianSmoothPart S q) *
        (modulus q ^ (-(2 + η)) * C) := by
      gcongr
      exact (hsmall _ ((le_max_right _ _).trans hq)).le
    _ ≤ _ := by
      have hp' := le_mul_of_one_le_left (norm_nonneg (gaussianSmoothPart S p : ℂ)) hsp
      have hq' := le_mul_of_one_le_left (norm_nonneg (gaussianSmoothPart S q : ℂ)) hsr
      calc
        _ ≤ (modulus (gaussianSmoothPart S s) * modulus (gaussianSmoothPart S p)) *
            (modulus (gaussianSmoothPart S r) * modulus (gaussianSmoothPart S q)) *
              (modulus q ^ (-(2 + η)) * C) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hp' hq' (norm_nonneg _) (by positivity))
            (by positivity)
        _ = _ := by dsimp only [C]; ring

theorem omega_gaussian_multiple_S_unit_ridout
    (r s : GaussianInt) (hr : r ≠ 0) (hs : s ≠ 0)
    (S : Finset GaussianInt) (hS : GaussianPrimeSet S) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℝ, 2 ≤ Q ∧ ∀ p q : GaussianInt, Q ≤ ‖(q : ℂ)‖ → p ≠ 0 →
      GaussianSupported S p → GaussianSupported S q → ‖(q : ℂ)‖ ^ (-ε) <
        ‖((r : ℂ) / (s : ℂ)) *
          ((2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) : ℝ) : ℂ) - (p : ℂ) / (q : ℂ)‖ := by
  have hx : 0 < ‖((r : ℂ) / (s : ℂ)) * (Lemniscate.Omega : ℂ)‖ := by
    rw [norm_mul, norm_omega]
    exact mul_pos (norm_pos_iff.mpr (div_ne_zero (GaussianInt.toComplex_eq_zero.not.mpr hr)
      (GaussianInt.toComplex_eq_zero.not.mpr hs))) Lemniscate.Omega_pos
  exact s_unit_of_twosided _ hx S hS (omega_gaussian_multiple_twosided_ridout r s hr hs S hS) ε hε

theorem omega_gaussian_multiple_pure_base
    (r s : GaussianInt) (hr : r ≠ 0) (hs : s ≠ 0)
    (base : GaussianInt) (hb : 1 < ‖(base : ℂ)‖) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : GaussianInt,
      ‖(base : ℂ)‖ ^ (-(1 + ε) * (n : ℝ)) <
        ‖((r : ℂ) / (s : ℂ)) *
          ((2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) : ℝ) : ℂ) -
          (p : ℂ) / (base : ℂ) ^ n‖ := by
  let α := (r : ℂ) / (s : ℂ)
  have hα : 0 < ‖α‖ := norm_pos_iff.mpr (div_ne_zero
    (GaussianInt.toComplex_eq_zero.not.mpr hr) (GaussianInt.toComplex_eq_zero.not.mpr hs))
  have hr₁ := modulus_one_le hr
  have hrp := zero_lt_one.trans_le hr₁
  have hb0 := zero_lt_one.trans hb
  have hb₀ : base ≠ 0 := GaussianInt.toComplex_eq_zero.not.mp (norm_pos_iff.mp hb0)
  let δ := min 1 (ε / 4)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  let ν := 1 + ε / 2
  have hν : 1 + δ < ν := by
    have hh : δ ≤ ε / 4 := min_le_right _ _
    dsimp only [ν]
    linarith
  let C := ‖α‖ * modulus r ^ (-ν)
  have hC : 0 < C := mul_pos hα (Real.rpow_pos_of_pos hrp _)
  obtain ⟨Q₀, _, hQ⟩ := omega_gaussian_partly_base base hb δ ν hδ.le (min_le_left _ _) hν
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt hb).eventually_ge_atTop Q₀)
  obtain ⟨N₁, hN₁⟩ := geometric_small_power (modulus base) δ hb hδ (inv_pos.mpr hrp)
  obtain ⟨N₂, hN₂⟩ := geometric_small_power (modulus base) (ε / 2) hb (half_pos hε) hC
  refine ⟨max (max N₀ N₁) N₂, fun n hn p => ?_⟩
  have hn₀ := (le_max_left N₀ N₁).trans ((le_max_left (max N₀ N₁) N₂).trans hn)
  have hn₁ := (le_max_right N₀ N₁).trans ((le_max_left (max N₀ N₁) N₂).trans hn)
  have hn₂ := (le_max_right (max N₀ N₁) N₂).trans hn
  have hpown : ((base ^ n : GaussianInt) : ℂ) = (base : ℂ) ^ n := GaussianInt.toComplex.map_pow base n
  have hheight : modulus (r * base ^ n) = modulus r * modulus base ^ n := by
    change ‖((r * base ^ n : GaussianInt) : ℂ)‖ = _
    rw [GaussianInt.toComplex_mul, hpown, norm_mul, norm_pow]
  have hge : modulus base ^ n ≤ modulus (r * base ^ n) := by
    rw [hheight]
    exact le_mul_of_one_le_left (pow_nonneg hb0.le _) hr₁
  have hco : modulus r ≤ modulus (r * base ^ n) ^ δ := by
    have hh := hN₁ n hn₁
    have hE : modulus base ^ (δ * (n : ℝ)) > 0 := Real.rpow_pos_of_pos hb0 _
    rw [show -δ * (n : ℝ) = -(δ * (n : ℝ)) by ring, Real.rpow_neg hb0.le] at hh
    have hh' : modulus r < modulus base ^ (δ * (n : ℝ)) :=
      (inv_lt_inv₀ hE hrp).mp hh
    refine hh'.le.trans ?_
    rw [mul_comm δ, Real.rpow_mul hb0.le, Real.rpow_natCast]
    exact Real.rpow_le_rpow (pow_nonneg hb0.le _) hge hδ.le
  have h := hQ (s * p) (r * base ^ n) r n ((hN₀ n hn₀).trans hge) rfl hco
  change _ < ‖α * (Lemniscate.Omega : ℂ) - (p : ℂ) / (base : ℂ) ^ n‖
  rw [← hpown, scale_ratio _ r s p _ hr hs (pow_ne_zero _ hb₀)]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left h hα)
  have hh : modulus (r * base ^ n) ^ (-ν) =
      modulus r ^ (-ν) * modulus base ^ (-ν * (n : ℝ)) := by
    rw [hheight, Real.mul_rpow hrp.le (pow_nonneg hb0.le _), ← Real.rpow_natCast,
      ← Real.rpow_mul hb0.le, mul_comm (n : ℝ)]
  rw [hh, ← mul_assoc]
  change modulus base ^ (-(1 + ε) * (n : ℝ)) ≤ C * modulus base ^ (-ν * (n : ℝ))
  have he : modulus base ^ (-(1 + ε) * (n : ℝ)) =
      modulus base ^ (-(ε / 2) * (n : ℝ)) * modulus base ^ (-ν * (n : ℝ)) := by
    rw [← Real.rpow_add hb0]
    congr 1
    dsimp only [ν]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right (hN₂ n hn₂).le (Real.rpow_nonneg hb0.le _)

theorem omega_gaussian_multiple_base_exponent
    (r s : GaussianInt) (hr : r ≠ 0) (hs : s ≠ 0)
    (base : GaussianInt) (hb : 1 < ‖(base : ℂ)‖) :
    sSup {ν : ℝ | 0 < ν ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : GaussianInt,
      ‖((r : ℂ) / (s : ℂ)) *
          ((2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) : ℝ) : ℂ) -
        (p : ℂ) / (base : ℂ) ^ n‖ < ‖(base : ℂ)‖ ^ (-(n : ℝ) * ν)} = (1 : ℝ) :=
  gaussian_base_exponent (((r : ℂ) / (s : ℂ)) * (Lemniscate.Omega : ℂ)) base hb
    (omega_gaussian_multiple_pure_base r s hr hs base hb)

end LemniscateDyadic
