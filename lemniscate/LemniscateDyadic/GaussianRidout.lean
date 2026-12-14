import LemniscateDyadic.GaussianBase
import LemniscateDyadic.GaussianProfiles
import LemniscateDyadic.GaussianTwoSidedMinor
import LemniscateDyadic.GaussianReduction

noncomputable section

namespace LemniscateDyadic

open Filter MeasureTheory QuadraticPi OAI.PiExponent GaussianProof
open LemniscateDataConstruction LemniscateExponentConditional LemniscateSameMinorBound
open scoped BigOperators Topology

private theorem no_unbounded_twosided_profile (Pq Pp : Finset GaussianInt) (a : GaussianInt → ℝ)
    (hdisj : Disjoint Pq Pp) (hprime : GaussianPrimeSet (Pq ∪ Pp))
    (ha : ∀ b ∈ Pq ∪ Pp, 0 ≤ a b) (ν : ℝ) (hν : 0 ≤ ν)
    (heff : 2 < ν + ((∑ b ∈ Pq, a b) + ∑ b ∈ Pp, a b)) :
    ¬ ∀ Q : ℝ, ∃ (p q : GaussianInt), Q ≤ modulus q ∧ p ≠ 0 ∧
      approximationError p q ≤ modulus q ^ (-ν) ∧
      (∀ b ∈ Pq, a b * Real.log (modulus q) ≤ valuationWeight b q) ∧
      (∀ b ∈ Pp, a b * Real.log (modulus q) ≤ valuationWeight b p) := by
  intro hbad
  let Uq := ∑ b ∈ Pq, a b
  let Up := ∑ b ∈ Pp, a b
  let U := Uq + Up
  have hU : 0 ≤ U := add_nonneg
    (Finset.sum_nonneg fun b hb => ha b (Finset.mem_union_left _ hb))
    (Finset.sum_nonneg fun b hb => ha b (Finset.mem_union_right _ hb))
  change 2 < ν + U at heff
  obtain ⟨d, hd, hn⟩ := exists_scalarData_twoSided (ν + U) fixedCost heff fixedCost_nonneg
  obtain ⟨T, hT⟩ := cofinal_minors d.B d.N d.square
  obtain ⟨X, hX, herr⟩ := error_margin d ν U hν hU
  let Good (p q : GaussianInt) := p ≠ 0 ∧ approximationError p q ≤ modulus q ^ (-ν) ∧
    (∀ b ∈ Pq, a b * Real.log (modulus q) ≤ valuationWeight b q) ∧
    (∀ b ∈ Pp, a b * Real.log (modulus q) ≤ valuationWeight b p)
  obtain ⟨p, q, hpq, hthreshold, hw⟩ := select_tuple d.B.m T X Good hbad
  have hq (i : Fin d.B.m) := (hpq i).1
  have hp (i : Fin d.B.m) := (hpq i).2.1
  let Q := weightProxy q
  have hQ := weightProxy_two_le hq
  let e := LemniscateAnalyticRemainder.remainder d Q
  have he := LemniscateAnalyticRemainder.tendsto_remainder d Q hQ
  let ac := arithmeticError d Q X + ((d.B.theta : ℝ) + 2 * U) / X
  let an := analyticCost d (2 * ν) X
  let cost := ac + an
  let x := (d.P.A : ℝ) * (1 - d.P.eta)
  have hcost : cost < 2 * LemniscateParameterMargin.budget d.P :=
    herr Q X le_rfl (fun i => (hw i).le)
  have hgap : cost < (ν + U) * (x - (d.B.theta : ℝ)) - (1 - (d.B.theta : ℝ)) := by
    rw [d.theta_eq]
    change cost < LemniscateParameterMargin.gap d.P
    linarith [LemniscateParameterMargin.budget_pos d.P,
      LemniscateParameterMargin.four_budget_le_gap d.P]
  have hcollision : 1 + cost < collisionLimit d := by
    have hb : LemniscateParameterMargin.budget d.P ≤ 1 / 4 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hcol := d.collision_margin
    change 3 < collisionLimit d at hcol
    linarith
  have hevent := (tendsto_const_nhds.add he : Tendsto (fun H => cost + e H) atTop (𝓝 (cost + 0)))
  have hgapEvent := hevent.eventually (Iio_mem_nhds (by simpa using hgap))
  have hcolEvent := ((tendsto_collisionRate d Q hQ).sub
    (tendsto_const_nhds.add he : Tendsto (fun H => 1 + cost + e H) atTop (𝓝 (1 + cost + 0)))).eventually
    (Ioi_mem_nhds (show 0 < collisionLimit d - (1 + cost + 0) by linarith))
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    (hgapEvent.and (hcolEvent.and ((eventually_cheap_label_card d Q hQ hd).and
      (eventually_cheap_numerator_label_card d Q hQ hn))))
  obtain ⟨H, hH₀, hH, S, hS, sel, _, hdet⟩ :=
    hT p q hp hq hthreshold (1 / (d.B.theta : ℝ)) le_rfl ⌈L⌉₊
  have hHR : 0 < (H : ℝ) := by exact_mod_cast hH
  have hH' : L ≤ (H : ℝ) := (Nat.le_ceil L).trans (by exact_mod_cast hH₀)
  obtain ⟨hgapH, hcolH, hcardq, hcardp⟩ := hL H hH'
  have hupper := analytic_bound ν hν d p q X hq hX (fun i => (hw i).le)
    (fun i => (hpq i).2.2.1) H hHR S sel hdet (norm_transport d p q hq H S hS sel)
  have hlower := twosided_lower d Pq Pp a hdisj hprime ha p q hq
    (fun b hb i => (hpq i).2.2.2.1 b hb) (fun b hb i => (hpq i).2.2.2.2 b hb)
    X H hX hHR (fun i => (hw i).le) hcardq hcardp S sel hdet
  obtain ⟨hm0, hm⟩ := mean_bounds d Q hQ H hHR
  change cost + e H < (ν + U) * (x - (d.B.theta : ℝ)) - (1 - (d.B.theta : ℝ)) at hgapH
  change 0 < collisionRate d Q H - (1 + cost + e H) at hcolH
  exact minor_bounds_contradiction (a := ac) (c := an) (e := e H) (ρ := collisionRate d Q H)
    heff hU (theta_lt_margin d (by linarith)) hm0 hm hgapH
    (by linarith only [hcolH]) hlower hupper

theorem omega_gaussian_twosided_ridout_reduced
    (S : Finset GaussianInt) (hS : GaussianPrimeSet S) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℝ, 2 ≤ Q ∧ ∀ (p q : GaussianInt), Q ≤ ‖(q : ℂ)‖ → p ≠ 0 → IsCoprime p q →
      ‖(gaussianSmoothPart S p : ℂ)‖ * ‖(gaussianSmoothPart S q : ℂ)‖ * ‖(q : ℂ)‖ ^ (-(2 + ε)) <
        ‖((2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) : ℝ) : ℂ) - (p : ℂ) / (q : ℂ)‖ := by
  change ∃ Q : ℝ, 2 ≤ Q ∧ ∀ (p q : GaussianInt), Q ≤ modulus q → p ≠ 0 → IsCoprime p q →
    ridoutWeight S ε p q < approximationError p q
  by_contra! h
  have hbad (Q : ℝ) : ∃ p q : GaussianInt, Q ≤ modulus q ∧ p ≠ 0 ∧ IsCoprime p q ∧
      approximationError p q ≤ ridoutWeight S ε p q := by
    obtain ⟨p, q, hq, hp, hcop, he⟩ := h (max Q 2) (le_max_right _ _)
    exact ⟨p, q, (le_max_left _ _).trans hq, hp, hcop, he⟩
  obtain ⟨Pq, Pp, a, ν, hd, hprime, ha, hν, heff, hfamily⟩ := GaussianProof.profiles_of_unbounded S hS ε hε hbad
  exact no_unbounded_twosided_profile Pq Pp a hd hprime ha ν hν heff hfamily

theorem omega_gaussian_twosided_ridout_nonzero
    (S : Finset GaussianInt) (hS : GaussianPrimeSet S) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℝ, 2 ≤ Q ∧ ∀ (p q : GaussianInt), Q ≤ ‖(q : ℂ)‖ → p ≠ 0 →
      ‖(gaussianSmoothPart S p : ℂ)‖ * ‖(gaussianSmoothPart S q : ℂ)‖ * ‖(q : ℂ)‖ ^ (-(2 + ε)) <
        ‖((2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) : ℝ) : ℂ) - (p : ℂ) / (q : ℂ)‖ := by
  change ∃ Q : ℝ, 2 ≤ Q ∧ ∀ (p q : GaussianInt), Q ≤ modulus q → p ≠ 0 →
    ridoutWeight S ε p q < approximationError p q
  obtain ⟨Q₀, _, hred⟩ := omega_gaussian_twosided_ridout_reduced S hS ε hε
  obtain ⟨δ, hδ, hgap⟩ := bounded_height_gap Q₀
  have hΩ := Lemniscate.Omega_pos
  obtain ⟨Q₁, hsmall⟩ := eventual_small_power hε
    (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (div_pos hδ (by positivity : 0 < 2 * Lemniscate.Omega)))
  refine ⟨max 2 Q₁, le_max_left _ _, fun p q hq hp => ?_⟩
  have hq0 := large_height_nonzero ((le_max_left 2 Q₁).trans hq)
  obtain ⟨g, p', q', hg, hp', hq', hcop, hP, hQ, hratio⟩ := reduce_fraction p q hp hq0
  have he : approximationError p q = approximationError p' q' := by
    unfold approximationError
    rw [hratio]
  by_cases hQ₀ : Q₀ ≤ modulus q'
  · have hr : ridoutWeight S ε p' q' < approximationError p' q' := hred p' q' hQ₀ hp' hcop
    rw [he, hP, hQ]
    exact (reduction_weight_le hS ε hε.le hg hp' hq').trans_lt hr
  · by_contra! hle
    have h := hle.trans (ridoutWeight_le hS ε hp hq0)
    have hqsmall := hsmall _ ((le_max_right _ _).trans hq)
    have htriangle := norm_sub_norm_le ((p : ℂ) / (q : ℂ)) (Lemniscate.Omega : ℂ)
    rw [norm_omega, norm_sub_rev] at htriangle
    change ‖(p : ℂ) / (q : ℂ)‖ - Lemniscate.Omega ≤ approximationError p q at htriangle
    have hb := mul_le_mul_of_nonneg_left (hqsmall.trans_le (min_le_left _ _)).le (norm_nonneg ((p : ℂ) / (q : ℂ)))
    have hr : ‖(p : ℂ) / (q : ℂ)‖ ≤ 2 * Lemniscate.Omega := by linarith only [h, htriangle, hb]
    have hh := (lt_div_iff₀ (show 0 < 2 * Lemniscate.Omega by positivity)).mp
      (hqsmall.trans_le (min_le_right _ _))
    have herr : approximationError p q < δ :=
      (h.trans (mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg (norm_nonneg _) _))).trans_lt
        (by simpa only [mul_comm] using hh)
    exact (not_lt_of_ge (hgap p' q' hq' (lt_of_not_ge hQ₀))) (he ▸ herr)

/-- Prime support is measured in Gaussian associate classes. -/
def GaussianSupported (S : Finset GaussianInt) (z : GaussianInt) : Prop :=
  ∀ p : GaussianInt, Prime p → p ∣ z → ∃ q ∈ S, Associated p q

private theorem full_smoothPart_modulus {S : Finset GaussianInt} (hS : GaussianPrimeSet S)
    {z : GaussianInt} (hz : z ≠ 0) (hs : GaussianSupported S z) :
    modulus (gaussianSmoothPart S z) = modulus z := by
  obtain ⟨u, hu⟩ := smoothPart_dvd hS z
  have hu0 : u ≠ 0 := right_ne_zero_of_mul (hu ▸ hz)
  have hunit : IsUnit u := by
    by_contra hn
    obtain ⟨p, hp, hd⟩ := WfDvdMonoid.exists_irreducible_factor hn hu0
    obtain ⟨b, hb, hab⟩ := hs p (irreducible_iff_prime.mp hp) (by rw [hu]; exact dvd_mul_of_dvd_right hd _)
    have hbu : b ∣ u := hab.dvd'.trans hd
    have hbpow : b ^ multiplicity b z ∣ gaussianSmoothPart S z :=
      Finset.dvd_prod_of_mem (fun p => p ^ multiplicity p z) hb
    have hsucc : b ^ (multiplicity b z + 1) ∣ z := by
      rw [pow_succ]
      exact (mul_dvd_mul hbpow hbu).trans ⟨1, by simpa only [mul_one] using hu⟩
    exact (Nat.not_succ_le_self _) ((FiniteMultiplicity.of_prime_left (hS.1 b hb) hz).le_multiplicity_of_pow_dvd hsucc)
  conv_rhs => rw [hu]
  change ‖(gaussianSmoothPart S z : ℂ)‖ = ‖((gaussianSmoothPart S z * u : GaussianInt) : ℂ)‖
  rw [GaussianInt.toComplex_mul, norm_mul, modulus_eq_one_of_unit hunit, mul_one]

theorem GaussianProof.s_unit_of_twosided (x : ℂ) (hx : 0 < ‖x‖)
    (S : Finset GaussianInt) (hS : GaussianPrimeSet S)
    (hbound : ∀ η : ℝ, 0 < η →
      ∃ Q : ℝ, 2 ≤ Q ∧ ∀ p q : GaussianInt, Q ≤ modulus q → p ≠ 0 →
        ridoutWeight S η p q < ‖x - (p : ℂ) / (q : ℂ)‖)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℝ, 2 ≤ Q ∧ ∀ p q : GaussianInt, Q ≤ modulus q → p ≠ 0 →
      GaussianSupported S p → GaussianSupported S q →
      modulus q ^ (-ε) < ‖x - (p : ℂ) / (q : ℂ)‖ := by
  obtain ⟨Q₀, hQ₀, hr⟩ := hbound (ε / 2) (half_pos hε)
  obtain ⟨Q₁, hsmall⟩ := eventual_small_power (half_pos hε)
    (lt_min zero_lt_one (half_pos hx))
  refine ⟨max Q₀ Q₁, hQ₀.trans (le_max_left _ _), fun p q hq hp hps hqs => ?_⟩
  have hq0 := large_height_nonzero (hQ₀.trans ((le_max_left _ _).trans hq))
  have hqR := norm_pos_iff.mpr (GaussianInt.toComplex_eq_zero.not.mpr hq0)
  have hb : ridoutWeight S (ε / 2) p q < ‖x - (p : ℂ) / (q : ℂ)‖ :=
    hr p q ((le_max_left _ _).trans hq) hp
  unfold ridoutWeight at hb
  rw [full_smoothPart_modulus hS hp hps, full_smoothPart_modulus hS hq0 hqs, ratio_power _ _ _ hqR, ← norm_div] at hb
  let E := modulus q ^ (-(ε / 2))
  have hE := hsmall _ ((le_max_right _ _).trans hq)
  have hE0 : 0 < E := Real.rpow_pos_of_pos hqR _
  have hEE : modulus q ^ (-ε) = E * E := by
    dsimp only [E]
    rw [← Real.rpow_add hqR]
    congr 1
    ring
  by_contra! herr
  rw [hEE] at herr
  have hclose : ‖x - (p : ℂ) / (q : ℂ)‖ < ‖x‖ / 2 :=
    (herr.trans (mul_le_of_le_one_left hE0.le (hE.trans_le (min_le_left _ _)).le)).trans_lt
      (hE.trans_le (min_le_right _ _))
  have ht := norm_sub_norm_le x ((p : ℂ) / (q : ℂ))
  have hratio : ‖x‖ / 2 ≤ ‖(p : ℂ) / (q : ℂ)‖ := by linarith only [ht, hclose]
  exact (not_lt_of_ge herr) ((mul_le_mul_of_nonneg_right
    ((hE.trans_le (min_le_right _ _)).le.trans hratio) hE0.le).trans_lt hb)

theorem omega_gaussian_S_unit_ridout
    (S : Finset GaussianInt) (hS : GaussianPrimeSet S) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℝ, 2 ≤ Q ∧ ∀ (p q : GaussianInt), Q ≤ ‖(q : ℂ)‖ → p ≠ 0 →
      GaussianSupported S p → GaussianSupported S q →
      ‖(q : ℂ)‖ ^ (-ε) <
        ‖((2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) : ℝ) : ℂ) - (p : ℂ) / (q : ℂ)‖ :=
  GaussianProof.s_unit_of_twosided (Lemniscate.Omega : ℂ) (norm_omega.symm ▸ Lemniscate.Omega_pos)
    S hS (omega_gaussian_twosided_ridout_nonzero S hS) ε hε

end LemniscateDyadic
