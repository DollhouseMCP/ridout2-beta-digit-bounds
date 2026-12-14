import LemniscateDyadic.Corollaries
import LemniscateDyadic.TwoSided

namespace LemniscateDyadic

open Filter GenContFract MeasureTheory QuadraticPi FinitePrimes
open scoped BigOperators Topology

/-- The bound holds for the true next partial quotient and, in its stronger form,
for the ratio of consecutive denominators. Mathlib indexes the first partial
denominator after the integer part by zero. -/
theorem omega_convergent_coupled_smooth_decay (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    ∀ᶠ k : ℕ in atTop,
      let q := (x.convergent k).den
      let p := (x.convergent k).num
      let sp := ((∏ r ∈ S, r ^ p.natAbs.factorization r : ℕ) : ℝ)
      let sq := ((∏ r ∈ S, r ^ q.factorization r : ℕ) : ℝ)
      ((x.convergent (k + 1)).den : ℝ) * sp * sq < (q : ℝ) ^ (1 + ε) ∧
      ∃ a : ℤ, (GenContFract.of x).partDens.get? k = some (a : ℝ) ∧
        (a : ℝ) * sp * sq < (q : ℝ) ^ ε := by
  let x := Lemniscate.Omega
  have hirr : Irrational x := omega_irrational
  have hconv : Tendsto (fun k : ℕ => (x.convergent k : ℝ)) atTop (𝓝 x) := by
    have h := GenContFract.of_convergence (v := x)
    change Tendsto (fun k => (GenContFract.of x).convs k) atTop (𝓝 x) at h
    simpa only [Real.convs_eq_convergent] using h
  obtain ⟨Q, _, hQ⟩ := omega_twosided_ridout_nonzero S ε hε
  change ∀ᶠ k : ℕ in atTop, _
  filter_upwards [(Internal.convergent_den_tendsto hirr).eventually_ge_atTop Q,
    hconv.eventually (Ioi_mem_nhds Lemniscate.Omega_pos)] with k hk hpos
  let q := (x.convergent k).den
  let q' := (x.convergent (k + 1)).den
  let p := (x.convergent k).num
  let sp := (smoothPart S p.natAbs : ℝ)
  let sq := (smoothPart S q : ℝ)
  have hq : 0 < (q : ℝ) := by exact_mod_cast (x.convergent k).pos
  have hq' : 0 < (q' : ℝ) := by exact_mod_cast (x.convergent (k + 1)).pos
  have hp : p ≠ 0 := by
    intro hp
    change 0 < (x.convergent k : ℝ) at hpos
    rw [Rat.cast_def] at hpos
    exact hpos.ne' (by simp [p, hp])
  have hb := hQ p q hk hp
  simp only [← smoothPart_eq_prod] at hb
  change sp * sq * (q : ℝ) ^ (-(2 + ε)) < |x - (p : ℝ) / q| at hb
  have he := GenContFract.abs_sub_convs_le (Internal.cf_not_terminated hirr k)
  rw [Real.convs_eq_convergent, ← Internal.cf_den_eq hirr k,
    ← Internal.cf_den_eq hirr (k + 1), Rat.cast_def] at he
  have h := (lt_div_iff₀ (mul_pos hq hq')).mp (hb.trans_le he)
  change sp * sq * (q : ℝ) ^ (-(2 + ε)) * ((q : ℝ) * q') < 1 at h
  have hpower : (q : ℝ) ^ (-(2 + ε)) * (q : ℝ) = (q : ℝ) ^ (-(1 + ε)) := by
    nth_rw 2 [← Real.rpow_one (q : ℝ)]
    rw [← Real.rpow_add hq]
    congr 1
    ring
  have hb' : (q' : ℝ) * sp * sq < (q : ℝ) ^ (1 + ε) := by
    rw [show sp * sq * (q : ℝ) ^ (-(2 + ε)) * ((q : ℝ) * q') =
      ((q' : ℝ) * sp * sq) * ((q : ℝ) ^ (-(2 + ε)) * (q : ℝ)) by ring,
      hpower, Real.rpow_neg hq.le, ← div_eq_mul_inv] at h
    simpa only [one_mul] using (div_lt_iff₀ (Real.rpow_pos_of_pos hq _)).mp h
  simp only [← smoothPart_eq_prod]
  obtain ⟨gp, hgp⟩ := Option.ne_none_iff_exists'.mp (Internal.cf_not_terminated hirr k)
  obtain ⟨a, ha⟩ := (GenContFract.of_partNum_eq_one_and_exists_int_partDen_eq hgp).2
  have hpart := GenContFract.partDen_eq_s_b hgp
  rw [ha] at hpart
  refine ⟨hb', a, hpart, ?_⟩
  have hrec := GenContFract.le_of_succ_get?_den hpart
  rw [← Internal.cf_den_eq hirr k, ← Internal.cf_den_eq hirr (k + 1)] at hrec
  change (a : ℝ) * sp * sq < (q : ℝ) ^ ε
  apply (lt_of_mul_lt_mul_left · hq.le)
  calc
    (q : ℝ) * (a * sp * sq) = ((a : ℝ) * (q : ℝ)) * sp * sq := by ring
    _ ≤ (q' : ℝ) * sp * sq := by gcongr
    _ < (q : ℝ) ^ (1 + ε) := hb'
    _ = (q : ℝ) * (q : ℝ) ^ ε := by rw [Real.rpow_add hq, Real.rpow_one]

theorem omega_convergent_numerator_smooth_content (S : Finset ℕ) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    Tendsto (fun k : ℕ =>
      Real.log ((∏ r ∈ S, r ^ (x.convergent k).num.natAbs.factorization r : ℕ) : ℝ) /
        Real.log ((x.convergent k).den : ℝ)) atTop (𝓝 0) := by
  let x := Lemniscate.Omega
  have hirr : Irrational x := omega_irrational
  change Tendsto (fun k : ℕ => Real.log
    ((∏ r ∈ S, r ^ (x.convergent k).num.natAbs.factorization r : ℕ) : ℝ) /
      Real.log ((x.convergent k).den : ℝ)) atTop (𝓝 0)
  simp only [← smoothPart_eq_prod]
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Internal.convergent_den_tendsto hirr).eventually_ge_atTop 2,
    omega_convergent_coupled_smooth_decay S ε hε] with k hk hb
  let q := (x.convergent k).den
  let sp := (smoothPart S (x.convergent k).num.natAbs : ℝ)
  let sq := (smoothPart S q : ℝ)
  have hq1 : 1 < (q : ℝ) := by exact_mod_cast (one_lt_two.trans_le hk)
  have hq := zero_lt_one.trans hq1
  have hs : 1 ≤ sp := by
    change (1 : ℝ) ≤ (smoothPart S (x.convergent k).num.natAbs : ℝ)
    exact_mod_cast smoothPart_pos S (x.convergent k).num.natAbs
  have hsq : 1 ≤ sq := by
    change (1 : ℝ) ≤ (smoothPart S q : ℝ)
    exact_mod_cast smoothPart_pos S q
  have hmono := GenContFract.of_den_mono (v := x) (n := k)
  rw [← Internal.cf_den_eq hirr k, ← Internal.cf_den_eq hirr (k + 1)] at hmono
  dsimp only at hb
  simp only [← smoothPart_eq_prod] at hb
  have hsp : sp < (q : ℝ) ^ ε := by
    apply (lt_of_mul_lt_mul_left · hq.le)
    calc
      (q : ℝ) * sp ≤ ((x.convergent (k + 1)).den : ℝ) * sp * sq := by
        calc
          _ ≤ ((x.convergent (k + 1)).den : ℝ) * sp := by gcongr
          _ ≤ _ := le_mul_of_one_le_right (by positivity) hsq
      _ < (q : ℝ) ^ (1 + ε) := hb.1
      _ = _ := by rw [Real.rpow_add hq, Real.rpow_one]
  have hlog := Real.log_lt_log (zero_lt_one.trans_le hs) hsp
  rw [Real.log_rpow hq] at hlog
  change dist (Real.log sp / Real.log (q : ℝ)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg hs) (Real.log_pos hq1).le)]
  exact (div_lt_iff₀ (Real.log_pos hq1)).mpr hlog

theorem omega_convergent_numerator_valuation (ℓ : ℕ) (hℓ : ℓ.Prime) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    Tendsto (fun k : ℕ =>
      ((x.convergent k).num.natAbs.factorization ℓ : ℝ) / Real.log ((x.convergent k).den : ℝ))
      atTop (𝓝 0) := by
  let x := Lemniscate.Omega
  change Tendsto (fun k : ℕ =>
    ((x.convergent k).num.natAbs.factorization ℓ : ℝ) / Real.log ((x.convergent k).den : ℝ))
    atTop (𝓝 0)
  have h : Tendsto (fun k : ℕ =>
      Real.log ((∏ r ∈ ({ℓ} : Finset ℕ), r ^ (x.convergent k).num.natAbs.factorization r : ℕ) : ℝ) /
        Real.log ((x.convergent k).den : ℝ)) atTop (𝓝 0) :=
    omega_convergent_numerator_smooth_content {ℓ}
  have hlog : 0 < Real.log (ℓ : ℝ) := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  simpa only [Finset.prod_singleton, Nat.cast_pow, Real.log_pow, mul_div_right_comm,
    mul_div_cancel_right₀ _ hlog.ne', zero_div] using h.div_const (Real.log (ℓ : ℝ))

end LemniscateDyadic
