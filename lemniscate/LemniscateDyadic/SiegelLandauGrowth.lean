import LemniscateDyadic.Analytic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.AbsMax

noncomputable section

namespace LemniscateDyadic.SiegelLandau

open MeasureTheory Set QuadraticPi Complex
open LemniscatePeriod LemniscateAnalytic LemniscateSameMinorBound

theorem period_bounds : 2 ≤ Lemniscate.Omega ∧ Lemniscate.Omega ≤ 4 := by
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  constructor
  · have h := intervalIntegral.integral_mono_on_of_le_Ioo h01
      (intervalIntegrable_const (c := (1 : ℝ))) Lemniscate.integrand_intervalIntegrable (by
        intro t ht
        have hlt := pow_lt_one₀ ht.1.le ht.2 (by norm_num : 4 ≠ 0)
        have hs := Real.sqrt_pos.2 (sub_pos.2 hlt)
        have hle : Real.sqrt (1 - t ^ 4) ≤ 1 := by
          simpa using Real.sqrt_le_sqrt (sub_le_self 1 (pow_nonneg ht.1.le 4))
        exact (le_div_iff₀ hs).2 (by simpa using hle))
    norm_num at h
    unfold Lemniscate.Omega
    linarith
  · have h := intervalIntegral.integral_mono_on_of_le_Ioo h01
      Lemniscate.integrand_intervalIntegrable Lemniscate.sqrt_pole_intervalIntegrable
      (fun t ht => Lemniscate.integrand_le_sqrt_pole (Ioo_subset_Icc_self ht))
    have hi : (∫ t : ℝ in (0 : ℝ)..1, 1 / Real.sqrt (1 - t)) = 2 := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (f := fun t => t ^ (-(1 / 2) : ℝ)) (a := 0) (b := 1) 1
      norm_num at hsub
      calc
        _ = ∫ t : ℝ in (0 : ℝ)..1, (1 - t) ^ (-(1 / 2) : ℝ) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le h01]
          intro t ht
          change 1 / Real.sqrt (1-t) = (1-t)^(-(1/2) : ℝ)
          rw [Real.sqrt_eq_rpow, one_div, Real.rpow_neg (sub_nonneg.mpr ht.2)]
        _ = _ := by
          rw [hsub, integral_rpow (Or.inl (by norm_num))]
          norm_num
    rw [hi] at h
    unfold Lemniscate.Omega
    linarith

private theorem thetaGaussian_le : thetaGaussianConstant ≤ 3 := by
  rw [thetaGaussianConstant, tsum_int_eq_zero_add_two_mul_tsum_pnat]
  · simp only [Int.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, Real.exp_zero]
    have hs : (∑' n : ℕ+, Real.exp (-Real.pi * ((1 / 2 : ℝ) * (n : ℤ) ^ 2))) ≤ 1 := by
      simp only [Int.cast_natCast]
      rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => Real.exp (-Real.pi * ((1 / 2 : ℝ) * (n : ℝ)^2)))]
      have ht : (∑' n : ℕ, Real.exp (-Real.pi * ((1 / 2 : ℝ) * ((n : ℝ) + 1)^2))) ≤
          ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) := by
        apply Summable.tsum_le_tsum _ _ (summable_geometric_two.mul_right (1 / 2) |>.congr
          (by intro n; rw [pow_succ]))
        · intro n
          rw [show (1 / 2 : ℝ) ^ (n + 1) = Real.exp (-(n + 1 : ℕ) * Real.log 2) by
            rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
            simp [one_div]]
          apply Real.exp_le_exp.mpr
          push_cast
          have hn : (n : ℝ) + 1 ≤ ((n : ℝ) + 1)^2 := by nlinarith
          nlinarith [Real.pi_gt_three, Real.log_two_lt_d9, mul_nonneg
            (show 0 ≤ (n : ℝ) + 1 by positivity) (show 0 ≤ Real.pi / 2 - Real.log 2 by
              linarith [Real.pi_gt_three, Real.log_two_lt_d9]),
            mul_nonneg (show 0 ≤ Real.pi / 2 by positivity) (sub_nonneg.mpr hn)]
        · have hinj : Function.Injective (fun n : ℕ => (n : ℤ) + 1) := by
            intro a b h
            exact Int.ofNat_inj.mp (add_right_cancel h)
          have hs := Summable.comp_injective thetaGaussian_summable hinj
          simpa only [Function.comp_def, Int.cast_add, Int.cast_natCast, Int.cast_one] using hs
      simpa only [Int.cast_natCast, Nat.cast_add, Nat.cast_one, pow_succ, tsum_mul_right,
        tsum_geometric_two, show (2 : ℝ) * (1 / 2) = 1 by norm_num] using ht
    rw [two_nsmul]
    linarith
  · intro n
    simp
  · exact thetaGaussian_summable

theorem theta_zero_one_le : 1 ≤ ‖squareTheta 0‖ := by
  have hs := (summable_jacobiTheta₂_term_iff 0 I).mpr (by simp)
  rw [squareTheta, jacobiTheta₂]
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.re_tsum hs]
  simp only [squareTheta_term_zero, Complex.ofReal_re]
  have hp : Summable (fun n : ℤ => Real.exp (-Real.pi * (n : ℝ)^2)) := by
    simpa only [squareTheta_term_zero, Complex.ofReal_re] using
      (Complex.hasSum_re hs.hasSum).summable
  simpa using hp.le_tsum 0 (fun n _ => (Real.exp_pos _).le)

theorem grid_multiplier_one_le (N : ℕ) (j : LemniscateGrid.Index N) :
    1 ≤ ‖omegaMultiplier (basePoint + (Lemniscate.Omega : ℂ) * LemniscateGrid.point j)‖ := by
  have hbase : basePoint = (Lemniscate.Omega : ℂ) * (1 + I) / 2 := by
    simp only [LemniscateSameMinorBound.basePoint, diagonalHalfPeriod,
      omegaPair_first, omegaPair_second]
    ring
  change 1 ≤ ‖squareTheta (omegaThetaArgument _)‖
  rw [LemniscateGrid.point_eq, ← Int.cast_natCast j.1.val, ← Int.cast_natCast j.2.val,
    omegaThetaArgument_add]
  have hz : omegaThetaArgument basePoint = 0 := by
    rw [hbase, omegaThetaArgument]
    have h : (Lemniscate.Omega : ℂ) ≠ 0 := by exact_mod_cast Lemniscate.Omega_ne_zero
    field_simp [h]
    ring
  rw [hz]
  exact theta_zero_one_le.trans ((show gaussianThetaNorm 0 = ‖squareTheta 0‖ by
    simp [gaussianThetaNorm]) ▸
      (gaussianThetaNorm_add_gaussian 0 (j.1.val : ℤ) (j.2.val : ℤ) ▸
        gaussianThetaNorm_le_norm (0 + (j.1.val : ℤ) + (j.2.val : ℤ) * I)))


private def latticePoint (a : ℤ × ℤ) : omegaPair.lattice :=
  ⟨(Lemniscate.Omega : ℂ) * (a.1 + a.2 * I),
    (squarePair_mem_lattice _ Lemniscate.Omega_ne_zero _).2 ⟨_, _, rfl⟩⟩

private theorem latticePoint_re (a) :
    (latticePoint a : ℂ).re = Lemniscate.Omega * a.1 := by
  simp [latticePoint, Complex.mul_re, Complex.mul_im]

private theorem latticePoint_im (a) :
    (latticePoint a : ℂ).im = Lemniscate.Omega * a.2 := by
  simp [latticePoint, Complex.mul_re, Complex.mul_im]

private def latticeEquiv : (ℤ × ℤ) ≃ omegaPair.lattice := by
  apply Equiv.ofBijective latticePoint
  constructor
  · intro a b h
    refine Prod.ext (Int.cast_injective (α := ℝ) ?_) (Int.cast_injective (α := ℝ) ?_)
    · apply mul_left_cancel₀ Lemniscate.Omega_ne_zero
      simpa only [latticePoint_re] using congrArg (fun l : omegaPair.lattice => (l : ℂ).re) h
    · apply mul_left_cancel₀ Lemniscate.Omega_ne_zero
      simpa only [latticePoint_im] using congrArg (fun l : omegaPair.lattice => (l : ℂ).im) h
  · intro z
    obtain ⟨a, b, h⟩ := (squarePair_mem_lattice _ Lemniscate.Omega_ne_zero _).1 z.property
    exact ⟨(a,b), Subtype.ext h.symm⟩

private def square (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)

private theorem square_mono : Monotone square := by
  intro n m h a ha
  simp only [square, Finset.mem_product, Finset.mem_Icc] at ha ⊢
  omega

private theorem lattice_sum_le (u : Finset (ℤ × ℤ)) :
    ∑ a ∈ u, ‖(latticePoint a : ℂ)‖ ^ (-3 : ℝ) ≤ 16 := by
  classical
  let n := u.sup (fun a => max a.1.natAbs a.2.natAbs)
  have hu : u ⊆ square n := by
    intro a ha
    have h := Finset.le_sup (f := fun a : ℤ × ℤ => max a.1.natAbs a.2.natAbs) ha
    simp only [square, Finset.mem_product, Finset.mem_Icc]
    have h₁ := (le_max_left a.1.natAbs a.2.natAbs).trans h
    have h₂ := (le_max_right a.1.natAbs a.2.natAbs).trans h
    change a.1.natAbs ≤ n at h₁
    change a.2.natAbs ≤ n at h₂
    omega
  apply (Finset.sum_le_sum_of_subset_of_nonneg hu (by intros; positivity)).trans
  have hz : square 0 = {(0,0)} := by ext; simp [square, Prod.ext_iff]
  let f := fun a : ℤ × ℤ => ‖(latticePoint a : ℂ)‖ ^ (-3 : ℝ)
  have hf : f (0,0) = 0 := by norm_num [f, latticePoint, Real.zero_rpow]
  have heq : ∑ a ∈ square n, f a = ∑ k ∈ Finset.range n, ∑ a ∈ square (k + 1) \ square k, f a := by
    rw [Finset.sum_eq_sum_range_sdiff square square_mono f, hz, Finset.sum_singleton, hf, zero_add]
  change ∑ a ∈ square n, f a ≤ 16
  rw [heq]
  have hstep (k : ℕ) : ∑ a ∈ square (k + 1) \ square k, f a ≤
      16 * (1 / ((k : ℝ)+1) - 1 / ((k : ℝ)+2)) := by
    have hcard (j : ℕ) : (square j).card = (2*j+1)^2 := by
      simp only [square, Finset.card_product, Int.card_Icc]
      rw [show (↑j + 1 - -↑j : ℤ) = (↑(2*j+1) : ℤ) by push_cast; ring, Int.toNat_natCast, pow_two]
    have hshell : ((square (k+1) \ square k).card : ℝ) = 8 * ((k : ℝ) + 1) := by
      have he : (square (k+1) \ square k).card = 8 * (k+1) := by
        rw [Finset.card_sdiff_of_subset (square_mono (Nat.le_succ k)), hcard, hcard]
        have h : (2*(k+1)+1)^2 = (2*k+1)^2 + 8*(k+1) := by ring
        rw [h, Nat.add_sub_cancel_left]
      exact_mod_cast he
    have hlower (a : ℤ × ℤ) (ha : a ∈ square (k+1) \ square k) :
        (k : ℝ) + 1 ≤ ‖(latticePoint a : ℂ)‖ := by
      have hc := (Finset.mem_sdiff.mp ha).2
      simp only [square, Finset.mem_product, Finset.mem_Icc, ← abs_le, not_and_or, not_le] at hc
      rcases hc with h | h
      · have hi : ((k : ℝ)+1) ≤ |(a.1 : ℝ)| := by exact_mod_cast (show (k : ℤ)+1 ≤ |a.1| by omega)
        have hn := Complex.abs_re_le_norm (latticePoint a : ℂ)
        rw [latticePoint_re, abs_mul, abs_of_pos Lemniscate.Omega_pos] at hn
        nlinarith [mul_nonneg (show 0 ≤ Lemniscate.Omega - 1 by linarith [period_bounds.1]) (abs_nonneg (a.1 : ℝ))]
      · have hi : ((k : ℝ)+1) ≤ |(a.2 : ℝ)| := by exact_mod_cast (show (k : ℤ)+1 ≤ |a.2| by omega)
        have hn := Complex.abs_im_le_norm (latticePoint a : ℂ)
        rw [latticePoint_im, abs_mul, abs_of_pos Lemniscate.Omega_pos] at hn
        nlinarith [mul_nonneg (show 0 ≤ Lemniscate.Omega - 1 by linarith [period_bounds.1]) (abs_nonneg (a.2 : ℝ))]
    calc
      _ ≤ ∑ _a ∈ square (k+1) \ square k, ((k : ℝ)+1) ^ (-3 : ℝ) :=
        Finset.sum_le_sum fun a ha => Real.rpow_le_rpow_of_nonpos (by positivity) (hlower a ha) (by norm_num)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, hshell, Real.rpow_neg (by positivity), Real.rpow_ofNat]
        have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
        field_simp
        nlinarith
  have htel : ∑ k ∈ Finset.range n, (1 / ((k : ℝ)+1) - 1 / ((k : ℝ)+2)) =
      1 - 1 / ((n : ℝ)+1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      ring_nf
  calc
    _ ≤ ∑ k ∈ Finset.range n, 16 * (1 / ((k : ℝ)+1) - 1 / ((k : ℝ)+2)) :=
      Finset.sum_le_sum fun k _ => hstep k
    _ ≤ _ := by rw [← Finset.mul_sum, htel]; linarith [show 0 ≤ 1 / ((n : ℝ)+1) by positivity]


private theorem lattice_sum_tsum :
    (∑' l : omegaPair.lattice, ‖(l : ℂ)‖ ^ (-3 : ℝ)) ≤ 16 := by
  rw [← latticeEquiv.tsum_eq]
  exact Real.tsum_le_of_sum_le (fun _ => by positivity) lattice_sum_le

private theorem norm_weierstrass_centered {z : ℂ}
    (hre : |z.re| ≤ Lemniscate.Omega / 2) (him : |z.im| ≤ Lemniscate.Omega / 2)
    (hz : Lemniscate.Omega / 2 ≤ ‖z‖) :
    ‖omegaPair.weierstrassP z‖ ≤ 32001 := by
  let g := fun l : omegaPair.lattice =>
    2000 * ‖(l : ℂ)‖ ^ (-3 : ℝ) + if l = 0 then 1 else 0
  classical
  have hsum : Summable g := by
    unfold g
    refine (Summable.mul_left _ ?_).add (((hasSum_ite_eq 0 (1 : ℝ)).summable))
    have h := ZLattice.summable_norm_rpow omegaPair.lattice (-3 : ℝ) (by simp; norm_num)
    exact h
  have hbound (l : omegaPair.lattice) :
    ‖1 / (z - (l : ℂ))^2 - 1 / (l : ℂ)^2‖ ≤ g l := by
    by_cases hl : l = 0
    · subst l
      have h : 1 ≤ ‖z‖ := by linarith [period_bounds.1]
      simp only [g, Submodule.coe_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), div_zero,
        norm_div, norm_one, norm_pow, norm_zero, Real.zero_rpow (by norm_num : (-3 : ℝ) ≠ 0),
        mul_zero, ite_true, zero_add]
      exact (div_le_one (by positivity)).2 (one_le_pow₀ h)
    have hz5 : ‖z‖ < 5 := by
      have h := Complex.norm_le_abs_re_add_abs_im z
      linarith [period_bounds.2]
    by_cases hh : 10 ≤ ‖(l : ℂ)‖
    · apply (PeriodPair.weierstrassP_bound 5 (by norm_num) z hz5 l (by linarith)).trans
      simp only [g, ite_eq_right hl, add_zero]
      gcongr
      norm_num
    · obtain ⟨a, rfl⟩ := latticeEquiv.surjective l
      change latticePoint a ≠ 0 at hl
      have hn : a.1 ≠ 0 ∨ a.2 ≠ 0 := by
        contrapose! hl
        apply Subtype.ext
        simp [latticePoint, hl.1, hl.2]
      have hpair : 2 ≤ ‖(latticePoint a : ℂ)‖ ∧ 1 ≤ ‖z - (latticePoint a : ℂ)‖ := by
        rcases hn with ha | ha
        · have hi : (1 : ℝ) ≤ |(a.1 : ℝ)| := by exact_mod_cast (show 1 ≤ |a.1| by rw [← Int.natCast_natAbs]; omega)
          have hn := Complex.abs_re_le_norm (latticePoint a : ℂ)
          have hd := Complex.abs_re_le_norm (z - (latticePoint a : ℂ))
          have hr := abs_sub_abs_le_abs_sub (Lemniscate.Omega * (a.1 : ℝ)) z.re
          rw [abs_mul, abs_of_pos Lemniscate.Omega_pos] at hr
          rw [← abs_sub_comm] at hr
          rw [latticePoint_re, abs_mul, abs_of_pos Lemniscate.Omega_pos] at hn
          rw [Complex.sub_re, latticePoint_re] at hd
          have hmul : Lemniscate.Omega ≤ Lemniscate.Omega * |(a.1 : ℝ)| := by
            simpa using mul_le_mul_of_nonneg_left hi Lemniscate.Omega_pos.le
          constructor <;> linarith [period_bounds.1]
        · have hi : (1 : ℝ) ≤ |(a.2 : ℝ)| := by exact_mod_cast (show 1 ≤ |a.2| by rw [← Int.natCast_natAbs]; omega)
          have hn := Complex.abs_im_le_norm (latticePoint a : ℂ)
          have hd := Complex.abs_im_le_norm (z - (latticePoint a : ℂ))
          have hr := abs_sub_abs_le_abs_sub (Lemniscate.Omega * (a.2 : ℝ)) z.im
          rw [abs_mul, abs_of_pos Lemniscate.Omega_pos] at hr
          rw [← abs_sub_comm] at hr
          rw [latticePoint_im, abs_mul, abs_of_pos Lemniscate.Omega_pos] at hn
          rw [Complex.sub_im, latticePoint_im] at hd
          have hmul : Lemniscate.Omega ≤ Lemniscate.Omega * |(a.2 : ℝ)| := by
            simpa using mul_le_mul_of_nonneg_left hi Lemniscate.Omega_pos.le
          constructor <;> linarith [period_bounds.1]
      have hh : ‖(latticePoint a : ℂ)‖ < 10 := lt_of_not_ge hh
      change ‖1 / (z - (latticePoint a : ℂ))^2 - 1 / (latticePoint a : ℂ)^2‖ ≤
        g (latticePoint a)
      calc
        ‖1 / (z - (latticePoint a : ℂ))^2 - 1 / (latticePoint a : ℂ)^2‖ ≤ (1 : ℝ) + 1 := by
          apply (norm_sub_le _ _).trans
          simp only [norm_div, norm_one, norm_pow]
          have h1 : 1 ≤ ‖(latticePoint a : ℂ)‖ := (by norm_num : (1 : ℝ) ≤ 2).trans hpair.1
          exact add_le_add ((div_le_one (pow_pos (zero_lt_one.trans_le hpair.2) _)).2 (one_le_pow₀ hpair.2))
            ((div_le_one (pow_pos (zero_lt_one.trans_le h1) _)).2 (one_le_pow₀ h1))
        _ ≤ _ := by
          simp only [g, ite_eq_right hl, add_zero, Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat,
            ← div_eq_mul_inv]
          apply (le_div_iff₀ (pow_pos (zero_lt_two.trans_le hpair.1) _)).2
          have hp := pow_le_pow_left₀ (norm_nonneg (latticePoint a : ℂ)) hh.le 3
          linarith
  change ‖∑' l : omegaPair.lattice, (1 / (z - (l : ℂ)) ^ 2 - 1 / (l : ℂ) ^ 2)‖ ≤ _
  apply (tsum_of_norm_bounded hsum.hasSum hbound).trans
  rw [show (∑' l : omegaPair.lattice, g l) =
      2000 * (∑' l : omegaPair.lattice, ‖(l : ℂ)‖ ^ (-3 : ℝ)) + 1 by
    unfold g
    rw [Summable.tsum_add, tsum_mul_left, tsum_ite_eq]
    · exact (ZLattice.summable_norm_rpow omegaPair.lattice (-3 : ℝ) (by simp; norm_num)).mul_left _
    · exact (hasSum_ite_eq 0 (1 : ℝ)).summable]
  linarith [lattice_sum_tsum]


private theorem multiplier_centered {z : ℂ} (him : |z.im| ≤ Lemniscate.Omega / 2) :
    ‖omegaMultiplier z‖ ≤ 20000 := by
  have hi : |(omegaThetaArgument z).im| ≤ 1 := by
    rw [abs_le] at him ⊢
    have hΩ : 0 < Lemniscate.Omega := Lemniscate.Omega_pos
    have he : (omegaThetaArgument z).im = z.im / Lemniscate.Omega - 1 / 2 := by
      simp [omegaThetaArgument, div_im, Complex.normSq_ofReal]
      field_simp
    rw [he]
    constructor <;> (apply le_of_sub_nonneg; field_simp; linarith)
  have hsq : (omegaThetaArgument z).im ^ 2 ≤ 1 := by
    nlinarith [mul_le_mul hi hi (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1), sq_abs (omegaThetaArgument z).im]
  have h := squareMultiplier_norm_le Lemniscate.Omega z
  change ‖omegaMultiplier z‖ ≤ thetaGaussianConstant *
    Real.exp (2 * Real.pi * (omegaThetaArgument z).im^2) at h
  have hp : 2 * Real.pi * (omegaThetaArgument z).im^2 ≤ 8 := by
    nlinarith [Real.pi_lt_four, mul_le_mul_of_nonneg_left hsq Real.pi_pos.le]
  calc
    _ ≤ thetaGaussianConstant * Real.exp (2 * Real.pi * (omegaThetaArgument z).im^2) := h
    _ ≤ 3 * Real.exp 8 :=
      mul_le_mul thetaGaussian_le (Real.exp_le_exp.mpr hp) (Real.exp_pos _).le (by norm_num)
    _ ≤ _ := by
      rw [show (8 : ℝ) = (8 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 8
      have h : Real.exp 1 ^ 8 ≤ (6561 : ℝ) := h.trans_eq (by norm_num)
      linarith only [h]

private theorem clearedX_centered {z : ℂ}
    (hre : |z.re| ≤ Lemniscate.Omega / 2) (him : |z.im| ≤ Lemniscate.Omega / 2) :
    ‖omegaClearedX z‖ ≤ (10 : ℝ)^14 := by
  have hOuter {w : ℂ} (hr : |w.re| ≤ Lemniscate.Omega / 2)
      (hi : |w.im| ≤ Lemniscate.Omega / 2) (hn : Lemniscate.Omega / 2 ≤ ‖w‖) :
      ‖omegaClearedX w‖ ≤ (10 : ℝ)^14 := by
    have hw : w ∉ omegaPair.lattice := by
      intro hw
      obtain ⟨a, b, h⟩ := (squarePair_mem_lattice _ Lemniscate.Omega_ne_zero _).1 hw
      have hw' : w = (latticePoint (a,b) : ℂ) := h
      rw [hw', latticePoint_re] at hr
      rw [hw', latticePoint_im] at hi
      rw [abs_mul, abs_of_pos Lemniscate.Omega_pos, mul_comm] at hr hi
      have ha : |(a : ℝ)| ≤ 1 / 2 := by
        apply (mul_le_mul_iff_left₀ Lemniscate.Omega_pos).mp
        linarith only [hr]
      have hb : |(b : ℝ)| ≤ 1 / 2 := by
        apply (mul_le_mul_iff_left₀ Lemniscate.Omega_pos).mp
        linarith only [hi]
      have ha0 : a = 0 := by
        rw [abs_le] at ha
        have hlo : (-1 : ℤ) < a := by exact_mod_cast (show -1 < (a : ℝ) by linarith)
        have hhi : a < (1 : ℤ) := by exact_mod_cast (show (a : ℝ) < 1 by linarith)
        omega
      have hb0 : b = 0 := by
        rw [abs_le] at hb
        have hlo : (-1 : ℤ) < b := by exact_mod_cast (show -1 < (b : ℝ) by linarith)
        have hhi : b < (1 : ℤ) := by exact_mod_cast (show (b : ℝ) < 1 by linarith)
        omega
      rw [h, ha0, hb0] at hn
      simp at hn
      linarith [Lemniscate.Omega_pos]
    rw [omegaClearedX_eq hw, norm_mul, norm_pow]
    have hm := pow_le_pow_left₀ (norm_nonneg _) (multiplier_centered hi) 2
    calc
      _ ≤ (20000 : ℝ)^2 * 32001 :=
        mul_le_mul hm (norm_weierstrass_centered hr hi hn) (norm_nonneg _) (by positivity)
      _ ≤ _ := by norm_num
  by_cases hz : Lemniscate.Omega / 2 ≤ ‖z‖
  · exact hOuter hre him hz
  · apply Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      (omegaClearedX_entire.diffContOnCl (s := Metric.ball 0 (Lemniscate.Omega / 2))) _ _
    · intro w hw
      have hw := Metric.frontier_ball_subset_sphere hw
      rw [Metric.mem_sphere, dist_zero_right] at hw
      exact hOuter ((abs_re_le_norm w).trans hw.le) ((abs_im_le_norm w).trans hw.le) hw.ge
    · exact subset_closure (by simpa [Metric.mem_ball] using lt_of_not_ge hz)

private theorem exists_centered (z : ℂ) : ∃ (w : ℂ) (l : omegaPair.lattice),
    z = w + l ∧ |w.re| ≤ Lemniscate.Omega / 2 ∧ |w.im| ≤ Lemniscate.Omega / 2 := by
  let a := ⌊z.re / Lemniscate.Omega + 1 / 2⌋
  let b := ⌊z.im / Lemniscate.Omega + 1 / 2⌋
  let l := latticePoint (a,b)
  refine ⟨z - (l : ℂ), l, by ring, ?_, ?_⟩
  · rw [sub_re, latticePoint_re, abs_le]
    have ha := Int.floor_le (z.re / Lemniscate.Omega + 1 / 2)
    have ha' := Int.lt_floor_add_one (z.re / Lemniscate.Omega + 1 / 2)
    change (a : ℝ) ≤ _ at ha
    change _ < (a : ℝ) + 1 at ha'
    constructor <;> apply le_of_sub_nonneg
    · have h := (le_div_iff₀ Lemniscate.Omega_pos).mp (show (a : ℝ) - 1 / 2 ≤ z.re / Lemniscate.Omega by linarith)
      linarith
    · have h := (div_le_iff₀ Lemniscate.Omega_pos).mp (show z.re / Lemniscate.Omega ≤ (a : ℝ) + 1 / 2 by linarith)
      linarith
  · rw [sub_im, latticePoint_im, abs_le]
    have hb := Int.floor_le (z.im / Lemniscate.Omega + 1 / 2)
    have hb' := Int.lt_floor_add_one (z.im / Lemniscate.Omega + 1 / 2)
    change (b : ℝ) ≤ _ at hb
    change _ < (b : ℝ) + 1 at hb'
    constructor <;> apply le_of_sub_nonneg
    · have h := (le_div_iff₀ Lemniscate.Omega_pos).mp (show (b : ℝ) - 1 / 2 ≤ z.im / Lemniscate.Omega by linarith)
      linarith
    · have h := (div_le_iff₀ Lemniscate.Omega_pos).mp (show z.im / Lemniscate.Omega ≤ (b : ℝ) + 1 / 2 by linarith)
      linarith


private theorem cleared_curve_equation (z : ℂ) :
    omegaClearedY z ^ 2 = omegaClearedX z ^ 3 - omegaMultiplier z ^ 4 * omegaClearedX z := by
  let : Countable omegaPair.lattice := countable_of_Lindelof_of_discrete
  have hcount : (omegaPair.lattice : Set ℂ).Countable := Set.to_countable _
  have heq : (fun z => omegaClearedY z ^ 2) =
      (fun z => omegaClearedX z ^ 3 - omegaMultiplier z ^ 4 * omegaClearedX z) := by
    apply Continuous.ext_on (hcount.dense_compl ℂ)
      (omegaClearedY_entire.continuous.pow _) ((omegaClearedX_entire.continuous.pow _).sub
        ((omegaMultiplier_entire.continuous.pow _).mul omegaClearedX_entire.continuous))
    intro w hw
    change w ∉ omegaPair.lattice at hw
    have h := square_curve_equation omegaPair rfl w hw
    rw [LemniscateOmegaNormalization.omegaPair_g₂_eq_four, div_self (by norm_num : (4 : ℂ) ≠ 0)] at h
    change omegaClearedY w ^ 2 = omegaClearedX w ^ 3 - omegaMultiplier w ^ 4 * omegaClearedX w
    simp only [omegaClearedX_eq hw, omegaClearedY_eq hw]
    linear_combination omegaMultiplier w ^ 6 * h
  exact congrFun heq z

private theorem clearedY_centered {z : ℂ}
    (hre : |z.re| ≤ Lemniscate.Omega / 2) (him : |z.im| ≤ Lemniscate.Omega / 2) :
    ‖omegaClearedY z‖ ≤ (10 : ℝ)^22 := by
  have h := congrArg (fun w : ℂ => ‖w‖) (cleared_curve_equation z)
  rw [norm_pow] at h
  have hn := norm_sub_le (omegaClearedX z ^ 3) (omegaMultiplier z ^ 4 * omegaClearedX z)
  rw [norm_pow, norm_mul, norm_pow] at hn
  have hx := clearedX_centered hre him
  have hm := multiplier_centered him
  have hc : ‖omegaClearedY z‖^2 ≤ ((10 : ℝ)^22)^2 := by
    rw [h]
    calc
      _ ≤ ‖omegaClearedX z‖^3 + ‖omegaMultiplier z‖^4 * ‖omegaClearedX z‖ := hn
      _ ≤ ((10 : ℝ)^14)^3 + (20000 : ℝ)^4 * (10 : ℝ)^14 := by gcongr
      _ ≤ _ := by norm_num
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) hc

/-- A uniform rational majorant for the three entire pole-cleared columns. -/
def growthBase : ℕ := 10^24

theorem growthBase_one_le : (1 : ℝ) ≤ growthBase := by norm_num [growthBase]

private theorem growth_of_centered {F f : ℂ → ℂ} {n : ℕ}
    (hF : Continuous F)
    (hproduct : ∀ z ∉ omegaPair.lattice, F z = omegaMultiplier z ^ n * f z)
    (hperiod : ∀ z w, w ∈ omegaPair.lattice → f (z+w) = f z)
    (hbound : ∀ z : ℂ, |z.re| ≤ Lemniscate.Omega/2 → |z.im| ≤ Lemniscate.Omega/2 →
      ‖F z‖ ≤ growthBase) (z : ℂ) :
    ‖F z‖ ≤ growthBase * (Real.exp (Real.pi * (omegaThetaArgument z).im ^ 2))^n := by
  obtain ⟨w,l,rfl,hr,hi⟩ := exists_centered z
  have heq := omegaWeightedNorm_periodic hF hproduct hperiod w l l.property
  have h1 (x : ℂ) : Real.exp (-Real.pi * (omegaThetaArgument x).im^2) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)
  have hw : omegaWeightedNorm F n w ≤ growthBase := by
    unfold omegaWeightedNorm
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (Real.exp_pos _).le (h1 w))).trans (hbound w hr hi)
  have hz := heq.trans_le hw
  let E := Real.exp (Real.pi * (omegaThetaArgument (w + l)).im^2)
  have hE : 0 < E := Real.exp_pos _
  have hiE : Real.exp (-Real.pi * (omegaThetaArgument (w + l)).im^2) = E⁻¹ := by
    rw [show -Real.pi * (omegaThetaArgument (w + l)).im^2 = -(Real.pi * (omegaThetaArgument (w + l)).im^2) by ring,
      Real.exp_neg]
  unfold omegaWeightedNorm at hz
  rw [hiE, inv_pow, inv_mul_eq_div] at hz
  exact (div_le_iff₀ (pow_pos hE _)).mp hz

theorem monomial_growth (D a b : ℕ) (hdegree : 2*a+3*b ≤ D) (z : ℂ) :
    ‖omegaMonomialColumn D a b z‖ ≤ (growthBase : ℝ)^D *
      Real.exp ((D : ℝ) * Real.pi * (omegaThetaArgument z).im ^ 2) := by
  let C : ℝ := growthBase
  let E := Real.exp (Real.pi * (omegaThetaArgument z).im ^ 2)
  have hC : 1 ≤ C := growthBase_one_le
  have hE : 0 < E := Real.exp_pos _
  have hs : ‖omegaMultiplier z‖ ≤ C * E := by
    simpa only [pow_one] using growth_of_centered (n := 1) (f := fun _ => 1)
      omegaMultiplier_entire.continuous (by intros; simp) (by intros; rfl)
      (fun w _ hi => (multiplier_centered hi).trans (by norm_num [growthBase])) z
  have hx : ‖omegaClearedX z‖ ≤ C * E^2 :=
    growth_of_centered omegaClearedX_entire.continuous (fun _ hz => omegaClearedX_eq hz)
      (fun w u hu => omegaPair.weierstrassP_add_coe w ⟨u,hu⟩)
      (fun w hr hi => (clearedX_centered hr hi).trans (by norm_num [growthBase])) z
  have hy : ‖omegaClearedY z‖ ≤ C * E^3 :=
    growth_of_centered (f := fun w => omegaPair.derivWeierstrassP w / 2)
      omegaClearedY_entire.continuous (fun _ hz => by rw [omegaClearedY_eq hz]; ring)
      (fun w u hu => by rw [omegaPair.derivWeierstrassP_add_coe w ⟨u,hu⟩])
      (fun w hr hi => (clearedY_centered hr hi).trans (by norm_num [growthBase])) z
  have he : D - (2*a+3*b) + 2*a + 3*b = D := by omega
  have hm : D - (2*a+3*b) + a + b ≤ D := by omega
  calc
    _ ≤ (C*E)^(D-(2*a+3*b)) * (C*E^2)^a * (C*E^3)^b := by
      simp only [omegaMonomialColumn, norm_mul, norm_pow]
      gcongr
    _ = C^(D-(2*a+3*b)+a+b) * E^D := by
      calc
        _ = C^(D-(2*a+3*b)+a+b) * E^(D-(2*a+3*b)+2*a+3*b) := by
          simp only [mul_pow, pow_add, pow_mul]
          ring
        _ = _ := by rw [he]
    _ ≤ C^D * E^D := by gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 2
      ring

theorem radius_bound : omegaGridRadiusCoefficient basePoint ≤ 26 := by
  unfold omegaGridRadiusCoefficient
  have hb : ‖basePoint‖ ≤ 4 := by
    rw [LemniscateSameMinorBound.basePoint, omega_diagonalHalfPeriod_eq, norm_div, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Lemniscate.Omega_pos]
    have hh := norm_add_le (1 : ℂ) I
    norm_num at hh ⊢
    nlinarith [mul_le_mul hh period_bounds.2 Lemniscate.Omega_pos.le (by norm_num : (0 : ℝ) ≤ 2)]
  have hs : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  nlinarith [mul_le_mul period_bounds.2 hs (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)]

theorem weightCost_bound : fixedWeightCost ≤ 256 := by
  have hs : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  have hb : ‖basePoint‖ ≤ 4 := by
    rw [LemniscateSameMinorBound.basePoint, omega_diagonalHalfPeriod_eq, norm_div, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Lemniscate.Omega_pos]
    have h := norm_add_le (1 : ℂ) I
    norm_num at h ⊢
    nlinarith [mul_le_mul h period_bounds.2 Lemniscate.Omega_pos.le (by norm_num : (0 : ℝ) ≤ 2)]
  unfold fixedWeightCost omegaWeightCost
  have h : omegaGridRadiusCoefficient basePoint + ‖basePoint‖ ≤ 30 := by linarith [radius_bound]
  have h0 : 0 ≤ omegaGridRadiusCoefficient basePoint + ‖basePoint‖ := by
    linarith [omegaGridRadiusCoefficient_one_le basePoint, norm_nonneg basePoint]
  nlinarith [mul_le_mul hs h h0 (by norm_num : (0 : ℝ) ≤ 2)]

theorem quadraticCost_bound :
    omegaQuadraticCost (growthBase : ℝ) 1 (omegaGridRadiusCoefficient basePoint) ≤ 1000 := by
  have hr : 0 ≤ omegaGridRadiusCoefficient basePoint := (by norm_num : (0 : ℝ) ≤ 1).trans
    (omegaGridRadiusCoefficient_one_le basePoint)
  have hd : omegaGridRadiusCoefficient basePoint / Lemniscate.Omega ≤ 13 :=
    (div_le_iff₀ Lemniscate.Omega_pos).2 (by linarith [radius_bound, period_bounds.1])
  have hl : Real.log (growthBase : ℝ) ≤ 72 := by
    rw [show (growthBase : ℝ) = (10 : ℝ)^24 by norm_num [growthBase], Real.log_pow]
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 10)
      (show (10 : ℝ) ≤ Real.exp 3 by
        rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 2)
          (show (5 / 2 : ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 3])
    rw [Real.log_exp] at h
    norm_num
    linarith only [h]
  unfold omegaQuadraticCost
  rw [mul_one]
  have hp := pow_le_pow_left₀
    (add_nonneg (div_nonneg hr Lemniscate.Omega_pos.le) zero_le_one)
    (show omegaGridRadiusCoefficient basePoint / Lemniscate.Omega + 1 ≤ 14 by linarith) 2
  nlinarith [mul_le_mul Real.pi_lt_four.le hp (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)]

end LemniscateDyadic.SiegelLandau
