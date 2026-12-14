import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A change of variables that removes both endpoint singularities at once. -/

noncomputable section
open Set MeasureTheory
namespace BetaPeriodsDirect

def weight (u v t : ℝ) : ℝ := t ^ (u - 1) * (1 - t) ^ (v - 1)
def betaR (u v : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, weight u v t
def fifth : ℝ := betaR (1 / 5) (1 / 5)
def Omega : ℝ := 2 * ∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)
def ratio : ℝ := Real.pi / Omega

theorem weight_cast (u v : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (weight u v t : ℂ) = (t : ℂ) ^ ((u : ℂ) - 1) * (1 - (t : ℂ)) ^ ((v : ℂ) - 1) := by
  rw [weight, Complex.ofReal_mul, Complex.ofReal_cpow ht.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le)]
  simp only [Complex.ofReal_sub, Complex.ofReal_one]

theorem beta_cast {u v : ℝ} (_hu : 0 < u) (_hv : 0 < v) :
    (betaR u v : ℂ) = Complex.betaIntegral (u : ℂ) (v : ℂ) := by
  rw [betaR, ← intervalIntegral.integral_ofReal, Complex.betaIntegral]
  exact intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun _ h => weight_cast u v h

theorem beta_integrable {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntervalIntegrable (weight u v) volume 0 1 := by
  have h := Complex.betaIntegral_convergent (u := u) (v := v) hu hv
  have hc : IntervalIntegrable (fun t => (weight u v t : ℂ)) volume 0 1 := by
    apply h.congr_uIoo
    rw [uIoo_of_le zero_le_one]
    exact fun _ ht => (weight_cast u v ht).symm
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hc ⊢
  exact Integrable.re hc

theorem beta_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < betaR u v := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (beta_integrable hu hv) ?_ zero_lt_one
  intro t ht
  exact mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)

theorem beta_one_one_eq_one : betaR 1 1 = 1 := by
  simp [betaR, weight]

def den (m : ℕ) (s : ℝ) := s ^ m + (1 - s) ^ m
def zetaR (m : ℕ) (s : ℝ) := (den m s)⁻¹ ^ ((m : ℝ)⁻¹)
def tau (m : ℕ) (s : ℝ) := s ^ m / den m s
def jac (m : ℕ) (s : ℝ) :=
  (m : ℝ) * s ^ (m - 1) * (1 - s) ^ (m - 1) / (den m s) ^ 2
def rho (m a b : ℕ) (s : ℝ) :=
  (m : ℝ) * s ^ (a - 1) * (1 - s) ^ (b - 1) * zetaR m s ^ (a + b)

variable {m a b : ℕ}

theorem den_pos (hm : 0 < m) (s : ℝ) : 0 < den m s := by
  have aux (x y : ℝ) (h : |x| < y) : 0 < x ^ m + y ^ m := by
    have hp := pow_lt_pow_left₀ h (abs_nonneg x) hm.ne'
    rw [← abs_pow] at hp
    linarith only [neg_le_abs (x ^ m), hp]
  unfold den
  rcases lt_trichotomy s 0 with hs | hs | hs
  · exact aux _ _ (by rw [abs_of_neg hs]; linarith)
  · simp [hs, hm.ne']
  · by_cases h : 1 ≤ s
    · rw [add_comm]
      exact aux _ _ (by rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith)
    · exact add_pos (pow_pos hs _) (pow_pos (sub_pos.mpr (lt_of_not_ge h)) _)

theorem root_pow_inv (hm : 0 < m) (s : ℝ) : zetaR m s ^ m = (den m s)⁻¹ :=
  Real.rpow_inv_natCast_pow (inv_pos.mpr (den_pos hm s)).le hm.ne'

theorem root_c1 (hm : 0 < m) : ContDiff ℝ 1 (zetaR m) := by
  have hd : ContDiff ℝ 1 (den m) := by unfold den; fun_prop
  exact (hd.inv (fun s => (den_pos hm s).ne')).rpow_const_of_ne
    (fun s => (inv_pos.mpr (den_pos hm s)).ne')

theorem tau_ends (hm : 0 < m) : tau m 0 = 0 ∧ tau m 1 = 1 := by
  simp [tau, den, hm.ne']

theorem pow_split {n : ℕ} (hn : 0 < n) (x : ℝ) : x ^ n = x ^ (n - 1) * x := by
  rw [← pow_succ, Nat.sub_add_cancel hn]

theorem tau_deriv (hm : 0 < m) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (tau m) (jac m s) s ∧ 0 ≤ jac m s := by
  constructor
  · have h₁ := hasDerivAt_pow m s
    have h₂ := ((hasDerivAt_id' s).const_sub (1 : ℝ)).pow m
    have h := h₁.div (h₁.add h₂) (den_pos hm s).ne'
    unfold tau jac den
    convert! h using 1
    simp only [Pi.pow_apply, Pi.add_apply]
    rw [pow_split hm s, pow_split hm (1 - s)]
    ring
  · exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs.1.le _))
      (pow_nonneg (sub_nonneg.mpr hs.2.le) _)) (sq_nonneg _)

theorem power_weight (hm : 0 < m) (a : ℕ) {w : ℝ} (hw : 0 < w) :
    (w ^ m) ^ ((a : ℝ) / m - 1) = w ^ a / w ^ m := by
  rw [Real.rpow_sub (pow_pos hw m), Real.rpow_one, ← Real.rpow_natCast_mul hw.le,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne'), Real.rpow_natCast]

theorem density_eq (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    weight ((a : ℝ) / m) ((b : ℝ) / m) (tau m s) * jac m s = rho m a b s := by
  have hd := den_pos hm s
  have hx := hs.1
  have hy := sub_pos.mpr hs.2
  have hz : 0 < zetaR m s := Real.rpow_pos_of_pos (inv_pos.mpr hd) _
  have ht : tau m s = (s * zetaR m s) ^ m := by
    rw [mul_pow, root_pow_inv hm, tau, div_eq_mul_inv]
  have hu : 1 - tau m s = ((1 - s) * zetaR m s) ^ m := by
    rw [mul_pow, root_pow_inv hm, tau, ← div_eq_mul_inv, one_sub_div hd.ne']
    simp [den]
  rw [weight, hu, ht, power_weight hm a (mul_pos hx hz), power_weight hm b (mul_pos hy hz),
    mul_pow, mul_pow, mul_pow, mul_pow, root_pow_inv hm, jac, rho, pow_add,
    pow_split hm s, pow_split hm (1 - s), pow_split ha s, pow_split hb (1 - s)]
  field_simp

/-- The change of variables theorem needs derivative information only in the interior. -/
theorem substitute (f f' g k : ℝ → ℝ) (hc : Continuous f) (he : f 0 = 0 ∧ f 1 = 1)
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x ∧ 0 ≤ f' x)
    (hk : ∀ x ∈ Ioo (0 : ℝ) 1, g (f x) * f' x = k x) :
    (∫ x in (0 : ℝ)..1, g x) = ∫ x in (0 : ℝ)..1, k x := by
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := 1) (g := g) (f' := f') hc.continuousOn
    (fun x hx => (hd x (by simpa using hx)).1)
    (fun x hx => (hd x (by simpa using hx)).2)
  rw [he.1, he.2] at h
  rw [← h]
  exact intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x hx => hk x hx

theorem beta_eq_regular (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) :
    betaR ((a : ℝ) / m) ((b : ℝ) / m) = ∫ s in (0 : ℝ)..1, rho m a b s := by
  have hc : Continuous (tau m) :=
    (continuous_id.pow m).div (by unfold den; fun_prop : Continuous (den m))
      (fun s => (den_pos hm s).ne')
  exact substitute (tau m) (jac m) (weight _ _) (rho m a b) hc (tau_ends hm)
    (fun _ hs => tau_deriv hm hs) (fun _ hs => density_eq hm ha hb hs)

theorem beta_quarter_eq : betaR (1 / 4) (1 / 2) = 2 * Omega := by
  unfold betaR Omega
  rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine substitute (fun x => x ^ 4) (fun x => 4 * x ^ 3) _ _ (by fun_prop)
    (by norm_num) ?_ ?_
  · intro x hx
    refine ⟨by simpa using hasDerivAt_pow 4 x, mul_nonneg (by norm_num) (pow_nonneg hx.1.le _)⟩
  · intro x hx
    have hy : 0 < 1 - x ^ 4 := sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 (by decide))
    have hp : (x ^ 4) ^ ((1 : ℝ) / 4 - 1) = x / x ^ 4 := by
      simpa using power_weight (m := 4) (by decide) 1 hx.1
    have hq : (1 - x ^ 4) ^ ((1 : ℝ) / 2 - 1) = 1 / Real.sqrt (1 - x ^ 4) := by
      rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, Real.rpow_neg hy.le,
        one_div (Real.sqrt _), Real.sqrt_eq_rpow]
    rw [weight, hp, hq]
    have hx0 := hx.1
    field_simp
    ring

theorem omega_pos : 0 < Omega := by
  have h : 0 < betaR (1 / 4) (1 / 2) := beta_pos (by norm_num) (by norm_num)
  rw [beta_quarter_eq] at h
  linarith

end BetaPeriodsDirect
