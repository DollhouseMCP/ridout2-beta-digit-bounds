import LemniscateDyadic.GaussianTransport
import LemniscateDyadic.GaussianIntegers
import LemniscateDyadic.Profiles

noncomputable section

namespace LemniscateDyadic.GaussianProof

open Filter Set QuadraticPi
open scoped BigOperators Topology

def approximationError (p q : GaussianInt) : ℝ :=
  ‖(Lemniscate.Omega : ℂ) - (p : ℂ) / (q : ℂ)‖

def ridoutWeight (S : Finset GaussianInt) (ε : ℝ) (p q : GaussianInt) : ℝ :=
  modulus (gaussianSmoothPart S p) * modulus (gaussianSmoothPart S q) * modulus q ^ (-(2 + ε))

theorem norm_omega : ‖(Lemniscate.Omega : ℂ)‖ = Lemniscate.Omega := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Lemniscate.Omega_pos]

theorem ratio_power (a b ε : ℝ) (hb : 0 < b) :
    a * b * b ^ (-(2 + ε)) = (a / b) * b ^ (-ε) := by
  calc
    _ = a * (b ^ (1 : ℝ) * b ^ (-(2 + ε))) := by rw [Real.rpow_one]; ring
    _ = a * b ^ (1 + -(2 + ε)) := by rw [Real.rpow_add hb]
    _ = a * b ^ (-1 + -ε) := by congr 2; ring
    _ = _ := by rw [Real.rpow_add hb, Real.rpow_neg_one]; ring

theorem ridoutWeight_le {S : Finset GaussianInt} (hS : GaussianPrimeSet S) (ε : ℝ)
    {p q : GaussianInt} (hp : p ≠ 0) (hq : q ≠ 0) :
    ridoutWeight S ε p q ≤ ‖(p : ℂ) / (q : ℂ)‖ * modulus q ^ (-ε) := by
  unfold ridoutWeight
  have hp' := modulus_dvd_le (smoothPart_dvd hS p) hp
  have hq' := modulus_dvd_le (smoothPart_dvd hS q) hq
  rw [norm_div, ← ratio_power _ _ ε (norm_pos_iff.mpr (GaussianInt.toComplex_eq_zero.not.mpr hq))]
  gcongr

theorem large_height_nonzero {q : GaussianInt} (hq : 2 ≤ modulus q) : q ≠ 0 := by
  intro hz
  norm_num [modulus, hz, GaussianInt.toComplex_zero] at hq

theorem eventual_small_power {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∃ Q : ℝ, ∀ y : ℝ, Q ≤ y → y ^ (-ε) < c :=
  eventually_atTop.mp ((tendsto_rpow_neg_atTop hε).eventually (Iio_mem_nhds hc))

private theorem ratios_tendsto {ε : ℝ} (hε : 0 < ε)
    {S : Finset GaussianInt} (hS : GaussianPrimeSet S)
    (p q : ℕ → GaussianInt) (hqt : Tendsto (fun n => modulus (q n)) atTop atTop)
    (hp : ∀ n, p n ≠ 0) (hq : ∀ n, q n ≠ 0)
    (he : ∀ n, approximationError (p n) (q n) ≤ ridoutWeight S ε (p n) (q n)) :
    Tendsto (fun n => (p n : ℂ) / (q n : ℂ)) atTop (𝓝 (Lemniscate.Omega : ℂ)) := by
  let r (n : ℕ) := (p n : ℂ) / (q n : ℂ)
  have ht := (tendsto_rpow_neg_atTop hε).comp hqt
  have hs (n : ℕ) : ‖(Lemniscate.Omega : ℂ) - r n‖ ≤ ‖r n‖ * modulus (q n) ^ (-ε) :=
    (he n).trans (ridoutWeight_le hS ε (hp n) (hq n))
  have hsmall : ∀ᶠ n in atTop, ‖(Lemniscate.Omega : ℂ) - r n‖ ≤
      2 * Lemniscate.Omega * modulus (q n) ^ (-ε) := by
    filter_upwards [ht.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn
    have hn' : modulus (q n) ^ (-ε) < 1 / 2 := hn
    have htriangle := norm_sub_norm_le (r n) (Lemniscate.Omega : ℂ)
    rw [norm_omega, norm_sub_rev] at htriangle
    have hr : ‖r n‖ ≤ 2 * Lemniscate.Omega := by
      have hh := mul_le_mul_of_nonneg_left hn'.le (norm_nonneg (r n))
      linarith only [htriangle, hs n, hh]
    exact (hs n).trans (mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg (norm_nonneg _) _))
  have hzero : Tendsto (fun n => ‖(Lemniscate.Omega : ℂ) - r n‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hsmall
      (by simpa only [mul_zero, Function.comp_apply] using ht.const_mul (2 * Lemniscate.Omega))
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [dist_eq_norm, norm_sub_rev] using hzero)

private theorem log_smoothPart_le {S : Finset GaussianInt} (hS : GaussianPrimeSet S)
    {z : GaussianInt} (hz : z ≠ 0) :
    Real.log (modulus (gaussianSmoothPart S z)) ≤ Real.log (modulus z) :=
  Real.log_le_log (norm_pos_iff.mpr (GaussianInt.toComplex_eq_zero.not.mpr (smoothPart_ne_zero hS hz)))
    (modulus_dvd_le (smoothPart_dvd hS z) hz)

private theorem valuationWeight_le {b z : GaussianInt} (hb : Prime b) (hz : z ≠ 0) :
    valuationWeight b z ≤ Real.log (modulus z) := by
  have hh : GaussianPrimeSet {b} := ⟨by simpa using hb, by simp⟩
  simpa only [log_smoothPart hh, Finset.sum_singleton] using log_smoothPart_le hh hz

set_option maxHeartbeats 1000000 in
theorem profiles_of_unbounded (S : Finset GaussianInt) (hS : GaussianPrimeSet S) (ε : ℝ) (hε : 0 < ε)
    (hbad : ∀ Q : ℝ, ∃ (p q : GaussianInt), Q ≤ modulus q ∧ p ≠ 0 ∧ IsCoprime p q ∧
      approximationError p q ≤ ridoutWeight S ε p q) :
    ∃ (Pq Pp : Finset GaussianInt) (a : GaussianInt → ℝ) (ν : ℝ),
      Disjoint Pq Pp ∧ GaussianPrimeSet (Pq ∪ Pp) ∧ (∀ b ∈ Pq ∪ Pp, 0 ≤ a b) ∧
      0 ≤ ν ∧ 2 < ν + ((∑ b ∈ Pq, a b) + ∑ b ∈ Pp, a b) ∧
      ∀ Q : ℝ, ∃ (p q : GaussianInt), Q ≤ modulus q ∧ p ≠ 0 ∧
        approximationError p q ≤ modulus q ^ (-ν) ∧
        (∀ b ∈ Pq, a b * Real.log (modulus q) ≤ valuationWeight b q) ∧
        (∀ b ∈ Pp, a b * Real.log (modulus q) ≤ valuationWeight b p) := by
  classical
  choose p q hq hp hcop he using fun n : ℕ => hbad ((n : ℝ) + 2)
  have hq2 (n : ℕ) : 2 ≤ modulus (q n) :=
    (by linarith [Nat.cast_nonneg (α := ℝ) n] : 2 ≤ (n : ℝ) + 2).trans (hq n)
  have hq0 (n : ℕ) := large_height_nonzero (hq2 n)
  have hqt : Tendsto (fun n => modulus (q n)) atTop atTop :=
    tendsto_atTop_mono (fun n => (by linarith only [hq n] : (n : ℝ) ≤ modulus (q n)))
      tendsto_natCast_atTop_atTop
  let r (n : ℕ) := (p n : ℂ) / (q n : ℂ)
  have hr : Tendsto r atTop (𝓝 (Lemniscate.Omega : ℂ)) := ratios_tendsto hε hS p q hqt hp hq0 he
  have hrnorm := hr.norm
  rw [norm_omega] at hrnorm
  have hq1 (n : ℕ) : 1 < modulus (q n) := one_lt_two.trans_le (hq2 n)
  have hlogq : Tendsto (fun n => Real.log (modulus (q n))) atTop atTop :=
    Real.tendsto_log_atTop.comp hqt
  have hlogr : Tendsto (fun n => Real.log ‖r n‖) atTop (𝓝 (Real.log Lemniscate.Omega)) :=
    (Real.continuousAt_log Lemniscate.Omega_pos.ne').tendsto.comp hrnorm
  have hratio : Tendsto (fun n => Real.log (modulus (p n)) / Real.log (modulus (q n))) atTop (𝓝 1) := by
    have ht := (hlogr.mul hlogq.inv_tendsto_atTop).const_add (1 : ℝ)
    apply (show Tendsto (fun n => 1 + Real.log ‖r n‖ * (Real.log (modulus (q n)))⁻¹) atTop (𝓝 1)
      by simpa only [mul_zero, add_zero, Pi.inv_apply] using ht).congr
    intro n
    have hb := (zero_lt_one.trans (hq1 n)).ne'
    have hprod : modulus (p n) = ‖r n‖ * modulus (q n) := by
      dsimp only [r]
      rw [norm_div, div_mul_cancel₀ _ hb]
    rw [hprod, Real.log_mul (norm_ne_zero_iff.mpr (div_ne_zero
      (GaussianInt.toComplex_eq_zero.not.mpr (hp n)) (GaussianInt.toComplex_eq_zero.not.mpr (hq0 n)))) hb]
    field_simp [(Real.log_pos (hq1 n)).ne']
    ring
  let P := S
  let J := ↥P × Bool
  let height (s : Bool) (n : ℕ) := if s then p n else q n
  let raw (n : ℕ) (b : J) :=
    valuationWeight b.1.val (height b.2 n) / Real.log (modulus (q n))
  let shares (n : ℕ) (b : J) := min 2 (raw n b)
  have hheight (s : Bool) (n : ℕ) : height s n ≠ 0 := by
    cases s
    · exact hq0 n
    · exact hp n
  have hbox (n : ℕ) : shares n ∈ Icc (0 : J → ℝ) (fun _ => 2) :=
    ⟨fun b => le_min (by norm_num) (div_nonneg (valuationWeight_nonneg (hS.1 b.1 b.1.property))
      (Real.log_pos (hq1 n)).le), fun b => min_le_left _ _⟩
  obtain ⟨u, hu, φ, hφ, huφ⟩ := isCompact_Icc.tendsto_subseq hbox
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  let limit (s : Bool) (b : GaussianInt) : ℝ := if hb : b ∈ P then u (⟨b, hb⟩, s) else 0
  have hlimit (s : Bool) (b : GaussianInt) (hb : b ∈ P) :
      Tendsto (fun n => valuationWeight b (height s (φ n)) / Real.log (modulus (q (φ n))))
        atTop (𝓝 (limit s b)) := by
    have ht := ((continuous_apply (⟨b, hb⟩, s)).continuousAt.tendsto).comp huφ
    rw [show limit s b = u (⟨b, hb⟩, s) by simp [limit, hb]]
    apply ht.congr'
    filter_upwards [(hratio.comp hφt).eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with n hn
    have hw := valuationWeight_le (hS.1 b hb) (hheight s (φ n))
    have hh := div_le_div_of_nonneg_right hw (Real.log_pos (hq1 (φ n))).le
    change min 2 (raw (φ n) (⟨b, hb⟩, s)) = raw (φ n) (⟨b, hb⟩, s)
    apply min_eq_right
    cases s
    · have hqlog := (Real.log_pos (hq1 (φ n))).ne'
      have : Real.log (modulus (q (φ n))) / Real.log (modulus (q (φ n))) = 1 := div_self hqlog
      have hh' : valuationWeight b (q (φ n)) / Real.log (modulus (q (φ n))) ≤ 1 := by
        simpa only [height, Bool.false_eq_true, ite_false, this] using hh
      exact hh'.trans (by norm_num)
    · exact hh.trans (le_of_lt hn)
  have hl0 (s : Bool) (b : GaussianInt) (hb : b ∈ P) : 0 ≤ limit s b := by
    simpa only [limit, dite_eq_left hb, Pi.zero_apply] using hu.1 (⟨b, hb⟩, s)
  let Pq := P.filter (fun b => 0 < limit false b)
  let Pp := P.filter (fun b => 0 < limit true b)
  have hdisj : Disjoint Pq Pp := by
    apply Finset.disjoint_left.mpr
    intro b hbq hbp
    obtain ⟨hb, hbq⟩ := Finset.mem_filter.mp hbq
    have hbp := (Finset.mem_filter.mp hbp).2
    have hb' := hS.1 b hb
    have hqev := (hlimit false b hb).eventually (Ioi_mem_nhds hbq)
    have hpev := (hlimit true b hb).eventually (Ioi_mem_nhds hbp)
    obtain ⟨n, hqn, hpn⟩ := (hqev.and hpev).exists
    have dvd_of_share (z : GaussianInt)
        (h : 0 < valuationWeight b z / Real.log (modulus (q (φ n)))) : b ∣ z := by
      by_contra hndvd
      simp [valuationWeight, multiplicity_eq_zero_of_not_dvd hndvd] at h
    have hdq := dvd_of_share (q (φ n)) hqn
    have hdp := dvd_of_share (p (φ n)) hpn
    exact hb'.not_isUnit ((hcop (φ n)).isUnit_of_dvd' hdp hdq)
  let Uq := ∑ b ∈ P, limit false b
  let Up := ∑ b ∈ P, limit true b
  let U := Uq + Up
  have hsumlim (s : Bool) :
      Tendsto (fun n => Real.log (modulus (gaussianSmoothPart S (height s (φ n)))) / Real.log (modulus (q (φ n))))
        atTop (𝓝 (∑ b ∈ P, limit s b)) := by
    simpa only [log_smoothPart hS, P, Finset.sum_div] using
      tendsto_finsetSum P (fun b hb => hlimit s b hb)
  have hUq : Uq ≤ 1 := le_of_tendsto_of_tendsto' (hsumlim false) tendsto_const_nhds (fun n => by
    apply (div_le_iff₀ (Real.log_pos (hq1 (φ n)))).2
    simpa only [height, Bool.false_eq_true, ite_false, one_mul] using
      log_smoothPart_le hS (hheight false (φ n)))
  have hUp : Up ≤ 1 := le_of_tendsto_of_tendsto' (hsumlim true) (hratio.comp hφt) (fun n => by
    apply div_le_div_of_nonneg_right _ (Real.log_pos (hq1 (φ n))).le
    exact log_smoothPart_le hS (hheight true (φ n)))
  have hU : U ≤ 2 := by dsimp [U]; linarith
  let slack := min (1 / 2 : ℝ) (ε / 8)
  have hsl : 0 < slack := lt_min (by norm_num) (by positivity)
  have hsl1 : slack ≤ 1 / 2 := min_le_left _ _
  have hsle : slack ≤ ε / 8 := min_le_right _ _
  let a (b : GaussianInt) := (1 - slack) * (limit false b + limit true b)
  let ν := 2 + ε / 2 - U
  have hν : 0 < ν := by dsimp [ν]; linarith
  have hsumactive (s : Bool) :
      (∑ b ∈ P.filter (fun b => 0 < limit s b), limit s b) = ∑ b ∈ P, limit s b := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro b hb hn
    have hnb : ¬ 0 < limit s b := fun h => hn (Finset.mem_filter.mpr ⟨hb, h⟩)
    exact le_antisymm (le_of_not_gt hnb) (hl0 s b hb)
  have hside (s : Bool) {b : GaussianInt} (hb : b ∈ P.filter (fun b => 0 < limit s b)) :
      a b = (1 - slack) * limit s b := by
    have hbP := (Finset.mem_filter.mp hb).1
    have hd := Finset.disjoint_left.mp hdisj
    cases s with
    | false =>
      have hz : limit true b = 0 := le_antisymm (le_of_not_gt (fun h =>
        hd hb (Finset.mem_filter.mpr ⟨hbP, h⟩))) (hl0 _ _ hbP)
      simp [a, hz]
    | true =>
      have hz : limit false b = 0 := le_antisymm (le_of_not_gt (fun h =>
        hd (Finset.mem_filter.mpr ⟨hbP, h⟩) hb)) (hl0 _ _ hbP)
      simp [a, hz]
  have hva (s : Bool) : (∑ b ∈ P.filter (fun b => 0 < limit s b), a b) =
      (1 - slack) * (∑ b ∈ P, limit s b) := by
    rw [← hsumactive s, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b hb => hside s hb
  have heff : 2 < ν + ((∑ b ∈ Pq, a b) + ∑ b ∈ Pp, a b) := by
    change 2 < ν + ((∑ b ∈ P.filter _, a b) + ∑ b ∈ P.filter _, a b)
    rw [hva false, hva true]
    have hh := mul_le_mul_of_nonneg_left hU hsl.le
    dsimp only [ν, U, Uq, Up] at *
    nlinarith only [hh, hsle, hε]
  have hprofile (s : Bool) : ∀ᶠ n in atTop,
      ∀ b ∈ P.filter (fun b => 0 < limit s b),
        a b * Real.log (modulus (q (φ n))) ≤ valuationWeight b (height s (φ n)) := by
    apply (eventually_all_finset _).2
    intro b hb
    obtain ⟨hbP, hbpos⟩ := Finset.mem_filter.mp hb
    have ha : a b < limit s b := by
      rw [hside s hb]
      nlinarith only [mul_pos hsl hbpos]
    filter_upwards [(hlimit s b hbP).eventually (Ioi_mem_nhds ha)] with n hn
    exact ((le_div_iff₀ (Real.log_pos (hq1 (φ n)))).mp hn.le)
  have herror : ∀ᶠ n in atTop, approximationError (p (φ n)) (q (φ n)) ≤
      modulus (q (φ n)) ^ (-ν) := by
    have hUlim := (hsumlim false).add (hsumlim true)
    have hlt : U < U + ε / 2 := by linarith
    filter_upwards [hUlim.eventually (Iio_mem_nhds hlt)] with n hn
    have hqR := zero_lt_one.trans (hq1 (φ n))
    have hlog := Real.log_pos (hq1 (φ n))
    have hn' : Real.log (modulus (gaussianSmoothPart S (q (φ n)))) / Real.log (modulus (q (φ n))) +
        Real.log (modulus (gaussianSmoothPart S (p (φ n)))) / Real.log (modulus (q (φ n))) < U + ε / 2 := hn
    rw [← add_div] at hn'
    have hh := (div_lt_iff₀ hlog).mp hn'
    refine (he (φ n)).trans ?_
    unfold ridoutWeight
    have hsp : 0 < modulus (gaussianSmoothPart S (p (φ n))) :=
      norm_pos_iff.mpr (GaussianInt.toComplex_eq_zero.not.mpr (smoothPart_ne_zero hS (hp (φ n))))
    have hsq : 0 < modulus (gaussianSmoothPart S (q (φ n))) :=
      norm_pos_iff.mpr (GaussianInt.toComplex_eq_zero.not.mpr (smoothPart_ne_zero hS (hq0 (φ n))))
    rw [← Real.exp_log hsp, ← Real.exp_log hsq, Real.rpow_def_of_pos hqR,
      Real.rpow_def_of_pos hqR, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp only [ν]
    nlinarith only [hh]
  refine ⟨Pq, Pp, a, ν, hdisj, ?_, ?_, hν.le, heff, fun Q => ?_⟩
  · have hsub : Pq ∪ Pp ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    exact ⟨fun b hb => hS.1 b (hsub hb),
      fun a ha b hb hne => hS.2 a (hsub ha) b (hsub hb) hne⟩
  · intro b hb
    have hsub := (Finset.mem_union.mp hb).elim (fun h => (Finset.mem_filter.mp h).1)
      (fun h => (Finset.mem_filter.mp h).1)
    exact mul_nonneg (by linarith only [hsl1]) (add_nonneg (hl0 _ _ hsub) (hl0 _ _ hsub))
  · obtain ⟨n, hQ, he, hq, hp'⟩ :=
      (((hqt.comp hφt).eventually_ge_atTop Q).and
        (herror.and ((hprofile false).and (hprofile true)))).exists
    exact ⟨p (φ n), q (φ n), hQ, hp (φ n), he, hq, hp'⟩

end LemniscateDyadic.GaussianProof
