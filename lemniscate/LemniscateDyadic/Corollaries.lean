import LemniscateDyadic.FiniteSmooth
import LemniscateDyadic.Profiles
import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions

/-! Digit blocks, continued-fraction denominators, and mixed-radix runs. -/

namespace LemniscateDyadic

open Filter GenContFract MeasureTheory QuadraticPi FinitePrimes
open scoped BigOperators Topology

/-- The denominator bound rules out rationality by using arbitrarily large written denominators. -/
theorem omega_irrational :
    Irrational (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) := by
  rintro ⟨r, hr⟩
  obtain ⟨Q, hQ2, hQ⟩ := omega_partly_smooth_finite_S ∅ 1 one_pos
  have hq : Q ≤ r.den * Q := Nat.le_mul_of_pos_left _ r.pos
  have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast (zero_lt_two.trans_le hQ2).ne'
  have hdR : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.pos.ne'
  have hf : (((r.num * (Q : ℤ)) : ℤ) : ℝ) / ((r.den * Q : ℕ) : ℝ) = (r : ℝ) := by
    rw [Rat.cast_def]
    push_cast
    field_simp
  have h := hQ _ hq (r.num * (Q : ℤ))
  rw [hf, hr, sub_self, abs_zero] at h
  exact (not_lt_of_ge (by positivity)) h

-- The continued-fraction infrastructure follows ArctanPartlySmooth/Corollaries.lean
-- (ca538a557bfa01eb90db45198b063d0bf85ff34f).
-- Copyright 2026 Mick Darling / Dollhouse Research. Apache-2.0.
theorem Internal.cf_not_terminated {x : ℝ} (hx : Irrational x) (n : ℕ) :
    ¬(GenContFract.of x).TerminatedAt n := by
  intro h
  obtain ⟨r, hr⟩ := GenContFract.exists_rat_eq_of_terminates (v := x) ⟨n, h⟩
  exact hx.ne_rat r hr

private theorem cf_integral_contsAux (x : ℝ) (n : ℕ) :
    ∃ c : GenContFract.Pair ℤ, (GenContFract.of x).contsAux n = c.map (↑) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · exact ⟨⟨1, 0⟩, by simp [contsAux, Pair.map]⟩
    · exact ⟨⟨⌊x⌋, 1⟩, by simp [contsAux, Pair.map, of_h_eq_floor]⟩
    · obtain ⟨p, hp⟩ := ih (n + 1) (by omega)
      cases hs : (GenContFract.of x).s.get? n with
      | none =>
        exact ⟨p, (contsAux_stable_of_terminated (n + 1).le_succ hs).trans hp⟩
      | some gp =>
        obtain ⟨pp, hpp⟩ := ih n (by omega)
        obtain ⟨ha, z, hb⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hs
        refine ⟨⟨z * p.a + pp.a, z * p.b + pp.b⟩, ?_⟩
        rw [contsAux_recurrence hs hpp hp, ha, hb]
        simp [Pair.map]

theorem Internal.cf_integral_conts (x : ℝ) (n : ℕ) :
    ∃ a b : ℤ, (GenContFract.of x).nums n = (a : ℝ) ∧
      (GenContFract.of x).dens n = (b : ℝ) := by
  obtain ⟨c, hc⟩ := cf_integral_contsAux x (n + 1)
  rw [← nth_cont_eq_succ_nth_contAux] at hc
  exact ⟨c.a, c.b, congrArg Pair.a hc, congrArg Pair.b hc⟩

open Internal in
theorem Internal.cf_den_eq {x : ℝ} (hx : Irrational x) (n : ℕ) :
    ((x.convergent n).den : ℝ) = (GenContFract.of x).dens n := by
  obtain ⟨a, b, ha, hb⟩ := cf_integral_conts x n
  obtain ⟨c, d, hc, hd⟩ := cf_integral_conts x (n + 1)
  have hdet := (SimpContFract.of x).determinant (cf_not_terminated hx n)
  change (GenContFract.of x).nums n * (GenContFract.of x).dens (n + 1) -
    (GenContFract.of x).dens n * (GenContFract.of x).nums (n + 1) = _ at hdet
  rw [ha, hb, hc, hd] at hdet
  have hdet' : a * d - b * c = (-1 : ℤ) ^ (n + 1) := by exact_mod_cast hdet
  have hcop : IsCoprime a b := by
    refine ⟨d * (-1) ^ (n + 1), -c * (-1) ^ (n + 1), ?_⟩
    calc
      _ = (a * d - b * c) * (-1) ^ (n + 1) := by ring
      _ = 1 := by rw [hdet', ← mul_pow]; simp
  have hpos : 0 < b := by
    have h := GenContFract.succ_nth_fib_le_of_nth_den (n := n)
      (Or.inr (cf_not_terminated hx (n - 1)))
    rw [hb] at h
    have h' : (0 : ℝ) < Nat.fib (n + 1) := by exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos n)
    exact_mod_cast h'.trans_le h
  have hconv : x.convergent n = (a : ℚ) / b := by
    apply Rat.cast_injective (α := ℝ)
    rw [← Real.convs_eq_convergent, GenContFract.conv_eq_num_div_den, ha, hb]
    norm_cast
  rw [hconv, hb]
  exact_mod_cast Rat.den_div_eq_of_coprime hpos (Int.isCoprime_iff_nat_coprime.mp hcop)

open Internal in
theorem Internal.convergent_den_tendsto {x : ℝ} (hx : Irrational x) :
    Tendsto (fun n => (x.convergent n).den) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  filter_upwards [eventually_ge_atTop (max B 5)] with n hn
  have h := GenContFract.succ_nth_fib_le_of_nth_den (n := n)
    (Or.inr (cf_not_terminated hx (n - 1)))
  rw [← cf_den_eq hx n] at h
  calc
    B ≤ n := (le_max_left _ _).trans hn
    _ ≤ Nat.fib (n + 1) := (Nat.le_fib_self ((le_max_right _ _).trans hn)).trans Nat.fib_le_fib_succ
    _ ≤ (x.convergent n).den := by exact_mod_cast h

open Internal

private theorem convergent_error_le {x : ℝ} (hx : Irrational x) (n : ℕ) :
    |x - ((x.convergent n).num : ℝ) / (x.convergent n).den| ≤
      ((x.convergent n).den : ℝ) ^ (-(2 : ℝ)) := by
  have hp : (0 : ℝ) < (x.convergent n).den := by exact_mod_cast (x.convergent n).pos
  have hmono := GenContFract.of_den_mono (v := x) (n := n)
  have h := GenContFract.abs_sub_convs_le (cf_not_terminated hx n)
  rw [Real.convs_eq_convergent, ← cf_den_eq hx n] at h
  rw [← cf_den_eq hx n] at hmono
  rw [← Rat.cast_def, Real.rpow_neg hp.le, Real.rpow_two, ← one_div]
  apply h.trans
  apply one_div_le_one_div_of_le (sq_pos_of_pos hp)
  rw [sq]
  exact mul_le_mul_of_nonneg_left hmono hp.le

/-- The logarithmic contribution of any fixed finite prime set to a convergent denominator
tends to zero relative to the logarithm of that denominator. -/
theorem omega_convergent_smooth_content (S : Finset ℕ) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    Tendsto (fun k : ℕ =>
      Real.log ((∏ r ∈ S, r ^ (x.convergent k).den.factorization r : ℕ) : ℝ) /
        Real.log ((x.convergent k).den : ℝ)) atTop (𝓝 0) := by
  let x := Lemniscate.Omega
  have hirr : Irrational x := omega_irrational
  change Tendsto (fun k : ℕ =>
    Real.log ((∏ r ∈ S, r ^ (x.convergent k).den.factorization r : ℕ) : ℝ) /
      Real.log ((x.convergent k).den : ℝ)) atTop (𝓝 0)
  simp only [← smoothPart_eq_prod]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Q, hQ2, hQ⟩ := omega_partly_smooth_finite_S S ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((convergent_den_tendsto hirr).eventually_ge_atTop Q)
  refine ⟨N, fun k hk => ?_⟩
  let q := (x.convergent k).den
  have hq : Q ≤ q := hN k hk
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (one_lt_two.trans_le (hQ2.trans hq))
  have hq0 := zero_lt_one.trans hq1
  have hlogq := Real.log_pos hq1
  have hs1 : (1 : ℝ) ≤ smoothPart S q := by exact_mod_cast smoothPart_pos S q
  have h := (hQ q hq (x.convergent k).num).trans_le (convergent_error_le hirr k)
  rw [← smoothPart_eq_prod, show -(2 : ℝ) = ε + -(2 + ε) by ring, Real.rpow_add hq0] at h
  have hs := lt_of_mul_lt_mul_right h (Real.rpow_nonneg hq0.le _)
  have hlog := Real.log_lt_log (zero_lt_one.trans_le hs1) hs
  rw [Real.log_rpow hq0] at hlog
  change dist (Real.log (smoothPart S q : ℝ) / Real.log (q : ℝ)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg hs1) hlogq.le)]
  exact (div_lt_iff₀ hlogq).mpr hlog

theorem omega_convergent_valuation (ℓ : ℕ) (hℓ : ℓ.Prime) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    Tendsto (fun k : ℕ =>
      ((x.convergent k).den.factorization ℓ : ℝ) / Real.log ((x.convergent k).den : ℝ))
      atTop (𝓝 0) := by
  let x := Lemniscate.Omega
  change Tendsto (fun k : ℕ =>
    ((x.convergent k).den.factorization ℓ : ℝ) / Real.log ((x.convergent k).den : ℝ)) atTop (𝓝 0)
  have h : Tendsto (fun k : ℕ =>
      Real.log ((∏ r ∈ ({ℓ} : Finset ℕ), r ^ (x.convergent k).den.factorization r : ℕ) : ℝ) /
        Real.log ((x.convergent k).den : ℝ)) atTop (𝓝 0) := omega_convergent_smooth_content {ℓ}
  have hl : 0 < Real.log (ℓ : ℝ) := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  simpa only [Finset.prod_singleton, Nat.cast_pow, Real.log_pow, mul_div_right_comm,
    mul_div_cancel_right₀ _ hl.ne', zero_div] using h.div_const (Real.log (ℓ : ℝ))

/-! The index of the first fractional digit is zero. The following notations expand
to integer floors in the statements, so no digit-expansion constant is required. -/

local notation "digit[" b "," x "," j "]" =>
  (⌊(b : ℝ) ^ (j + 1) * x⌋ - (b : ℤ) * ⌊(b : ℝ) ^ j * x⌋)

-- Equal digits telescope after applying the same radix recurrence to the two prefixes.
private theorem equal_block_floor (b : ℕ) (x : ℝ) (i s L : ℕ)
    (heq : ∀ j < L, digit[b, x, i + j] = digit[b, x, i + s + j]) :
    ⌊(b : ℝ) ^ (i + s + L) * x⌋ - ⌊(b : ℝ) ^ (i + L) * x⌋ =
      (b : ℤ) ^ L * (⌊(b : ℝ) ^ (i + s) * x⌋ - ⌊(b : ℝ) ^ i * x⌋) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hn := heq L (Nat.lt_succ_self _)
    have hp := ih fun j hj => heq j (Nat.lt_succ_of_lt hj)
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    rw [show ⌊(b : ℝ) ^ (i + s + L + 1) * x⌋ - ⌊(b : ℝ) ^ (i + L + 1) * x⌋ =
      (b : ℤ) * (⌊(b : ℝ) ^ (i + s + L) * x⌋ - ⌊(b : ℝ) ^ (i + L) * x⌋) by
        linear_combination -hn]
    rw [hp, pow_succ', mul_assoc]

private theorem equal_block_error (b : ℕ) (hb : 2 ≤ b) (x : ℝ) (i s L : ℕ)
    (heq : ∀ j < L, digit[b, x, i + j] = digit[b, x, i + s + j]) :
    ∃ p : ℤ, |((b ^ i * (b ^ s - 1) : ℕ) : ℝ) * x - (p : ℝ)| < 1 / (b : ℝ) ^ L := by
  let p := ⌊(b : ℝ) ^ (i + s) * x⌋ - ⌊(b : ℝ) ^ i * x⌋
  refine ⟨p, ?_⟩
  have hb0 : 0 < b := zero_lt_two.trans_le hb
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb0
  have hs1 : 1 ≤ b ^ s := Nat.one_le_pow s b hb0
  have hfloor : ((⌊(b : ℝ) ^ (i + s + L) * x⌋ : ℤ) : ℝ) -
      ((⌊(b : ℝ) ^ (i + L) * x⌋ : ℤ) : ℝ) = (b : ℝ) ^ L * (p : ℝ) := by
    dsimp only [p]
    exact_mod_cast equal_block_floor b x i s L heq
  have he : (b : ℝ) ^ L * (((b ^ i * (b ^ s - 1) : ℕ) : ℝ) * x - (p : ℝ)) =
      ((b : ℝ) ^ (i + s + L) * x - (⌊(b : ℝ) ^ (i + s + L) * x⌋ : ℝ)) -
        ((b : ℝ) ^ (i + L) * x - (⌊(b : ℝ) ^ (i + L) * x⌋ : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_sub hs1, Nat.cast_pow, Nat.cast_pow, Nat.cast_one,
      pow_add (b : ℝ) (i + s) L, pow_add (b : ℝ) i s, pow_add (b : ℝ) i L]
    rw [pow_add (b : ℝ) (i + s) L, pow_add (b : ℝ) i s, pow_add (b : ℝ) i L] at hfloor
    linear_combination hfloor
  rw [lt_div_iff₀ (pow_pos hbR _), mul_comm, ← abs_of_pos (pow_pos hbR L), ← abs_mul, he, abs_lt]
  have hl₁ := Int.floor_le ((b : ℝ) ^ (i + s + L) * x)
  have hu₁ := Int.lt_floor_add_one ((b : ℝ) ^ (i + s + L) * x)
  have hl₂ := Int.floor_le ((b : ℝ) ^ (i + L) * x)
  have hu₂ := Int.lt_floor_add_one ((b : ℝ) ^ (i + L) * x)
  constructor <;> linarith only [hl₁, hu₁, hl₂, hu₂]

/-- The written denominator of two equal blocks yields their separation. -/
theorem Internal.equal_block_separation {x : ℝ} (hridout : DenominatorRidoutBound x)
    (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i s L : ℕ, 1 ≤ s → N ≤ i + s →
      (∀ j < L, digit[b, x, i + j] = digit[b, x, i + s + j]) →
      (L : ℝ) < s + ε * ((i + s : ℕ) : ℝ) := by
  have hb0 := zero_lt_two.trans_le hb
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (one_lt_two.trans_le hb)
  have hbR := zero_lt_one.trans hb1
  obtain ⟨Q, _, hQ⟩ := hridout b.primeFactors ε hε
  refine ⟨2 * Q, fun i s L hs hi heq => ?_⟩
  let q := b ^ i * (b ^ s - 1)
  have hbs : 2 ≤ b ^ s := hb.trans (Nat.le_self_pow (by omega : s ≠ 0) b)
  have hdiff : 0 < b ^ s - 1 := by omega
  have hq0 : 0 < q := mul_pos (pow_pos hb0 _) hdiff
  have hhalf : b ^ (i + s) ≤ 2 * q := by
    rw [pow_add, show 2 * q = b ^ i * (2 * (b ^ s - 1)) by dsimp [q]; ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have hqQ : Q ≤ q := by
    have ht : i + s < b ^ (i + s) := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hb _)
    omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hq_le : (q : ℝ) ≤ (b : ℝ) ^ (i + s) := by
    rw [← Nat.cast_pow]
    exact_mod_cast (show q ≤ b ^ (i + s) by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hbn : smoothPart b.primeFactors (b ^ i) = b ^ i := by
    apply smoothPart_eq_self_of_primeFactors_subset (pow_pos hb0 _)
    cases i with
    | zero => simp
    | succ i => rw [Nat.primeFactors_pow_succ]
  have hsm : (b : ℝ) ^ i ≤ (smoothPart b.primeFactors q : ℝ) := by
    rw [← Nat.cast_pow]
    exact_mod_cast (show b ^ i ≤ smoothPart b.primeFactors q by
      rw [show q = b ^ i * (b ^ s - 1) by rfl, smoothPart_mul _ (pow_ne_zero _ hb0.ne') hdiff.ne', hbn]
      exact Nat.le_mul_of_pos_right _ (smoothPart_pos _ _))
  obtain ⟨p, hp⟩ := equal_block_error b hb x i s L heq
  have h := hQ q hqQ p
  have hscaled := mul_lt_mul_of_pos_right h hqR
  rw [← abs_of_pos hqR, ← abs_mul, abs_of_pos hqR] at hscaled
  have he' : (x - (p : ℝ) / q) * (q : ℝ) = (q : ℝ) * x - (p : ℝ) := by
    field_simp [hqR.ne']
  have hpower : (q : ℝ) ^ (-(2 + ε)) * (q : ℝ) = (q : ℝ) ^ (-(1 + ε)) := by
    nth_rw 2 [← Real.rpow_one (q : ℝ)]
    rw [← Real.rpow_add hqR]
    congr 1
    ring
  rw [he', mul_assoc, hpower] at hscaled
  have hlower : (b : ℝ) ^ i * ((b : ℝ) ^ (i + s)) ^ (-(1 + ε)) < 1 / (b : ℝ) ^ L := by
    calc
      _ ≤ (smoothPart b.primeFactors q : ℝ) * (q : ℝ) ^ (-(1 + ε)) :=
        mul_le_mul_of_nonneg hsm (Real.rpow_le_rpow_of_nonpos hqR hq_le (by linarith))
          (by positivity) (by positivity)
      _ < |(q : ℝ) * x - (p : ℝ)| := hscaled
      _ < _ := hp
  rw [← Real.rpow_natCast (b : ℝ) i, ← Real.rpow_natCast (b : ℝ) (i + s),
    ← Real.rpow_mul hbR.le, ← Real.rpow_add hbR, one_div,
    ← Real.rpow_natCast (b : ℝ) L, ← Real.rpow_neg hbR.le] at hlower
  have hExp := (Real.rpow_lt_rpow_left_iff hb1).mp hlower
  push_cast at hExp ⊢
  nlinarith only [hExp]

/-- Yu §5.2. Equal blocks starting after `i` and `i+s` digits satisfy this bound
uniformly in both starting positions. -/
theorem omega_equal_block_separation (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    ∃ N : ℕ, ∀ i s L : ℕ, 1 ≤ s → N ≤ i + s →
      (∀ j < L, digit[b, x, i + j] = digit[b, x, i + s + j]) →
      (L : ℝ) < s + ε * ((i + s : ℕ) : ℝ) :=
  Internal.equal_block_separation (fun S ε hε => by
    simpa only [smoothPart_eq_prod] using omega_partly_smooth_finite_S S ε hε) b hb ε hε

/-- Uniform exclusion of periodic prefixes of length `⌈ε n⌉` for periods at most `K`. -/
theorem omega_fixed_period_digit_bound (b : ℕ) (hb : 2 ≤ b) (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 1 ≤ k → k ≤ K →
      ¬ (∀ j : ℕ, j + k < ⌈ε * (n : ℝ)⌉₊ → digit[b, x, n + j] = digit[b, x, n + j + k]) := by
  obtain ⟨N₀, hN₀⟩ := omega_equal_block_separation b hb (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((2 + ε / 2) * (K : ℝ) / (ε / 2))
  refine ⟨max N₀ N₁, fun n hn k hk hkK hper => ?_⟩
  let L : ℕ := ⌈ε * (n : ℝ)⌉₊
  have ht := hN₀ n k (L - k) hk (by omega) (fun j hj => by
    rw [Nat.add_right_comm n k j]
    exact hper j (by omega))
  have hnR : (N₁ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hkR : (k : ℝ) ≤ K := by exact_mod_cast hkK
  have hscale := (div_lt_iff₀ (half_pos hε)).mp (hN₁.trans_le hnR)
  have hkScale := mul_le_mul_of_nonneg_left hkR (by linarith : 0 ≤ 2 + ε / 2)
  have hL : ε * (n : ℝ) ≤ (L : ℝ) := Nat.le_ceil _
  have hsub : (L : ℝ) ≤ ((L - k : ℕ) : ℝ) + k := by
    exact_mod_cast (show L ≤ L - k + k by omega)
  push_cast at ht
  nlinarith only [ht, hscale, hkScale, hL, hsub]

/-- A period-`k` word can be supplied as its periodic extension to all natural indices. -/
theorem omega_fixed_period_word_bound (b : ℕ) (hb : 2 ≤ b) (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 1 ≤ k → k ≤ K →
      ∀ w : ℕ → ℤ, Function.Periodic w k →
        ¬ (∀ j : ℕ, j < ⌈ε * (n : ℝ)⌉₊ → digit[b, x, n + j] = w j) := by
  obtain ⟨N, hN⟩ := omega_fixed_period_digit_bound b hb K ε hε
  exact ⟨N, fun n hn k hk hkK w hw hm => hN n hn k hk hkK fun j hj => by
    rw [show n + j + k = n + (j + k) by omega, hm j (by omega), hm (j + k) hj, hw j]⟩

theorem omega_base_digit_runs (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (¬ ∀ j : ℕ, j < ⌈ε * (n : ℝ)⌉₊ → digit[b, x, n + j] = 0) ∧
      (¬ ∀ j : ℕ, j < ⌈ε * (n : ℝ)⌉₊ → digit[b, x, n + j] = (b : ℤ) - 1) := by
  obtain ⟨N, hN⟩ := omega_fixed_period_word_bound b hb 1 ε hε
  exact ⟨N, fun n hn => ⟨hN n hn 1 le_rfl le_rfl _ (fun _ => rfl),
    hN n hn 1 le_rfl le_rfl _ (fun _ => rfl)⟩⟩

theorem omega_dyadic_digit_runs (ε : ℝ) (hε : 0 < ε) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (¬ ∀ j : ℕ, j < ⌈ε * (n : ℝ)⌉₊ → digit[2, x, n + j] = 0) ∧
      (¬ ∀ j : ℕ, j < ⌈ε * (n : ℝ)⌉₊ → digit[2, x, n + j] = 1) := by
  simpa only [Nat.cast_ofNat, Int.reduceSub] using omega_base_digit_runs 2 le_rfl ε hε

theorem omega_dyadic_fixed_period_digit_bound (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 1 ≤ k → k ≤ K →
      ¬ (∀ j : ℕ, j + k < ⌈ε * (n : ℝ)⌉₊ → digit[2, x, n + j] = digit[2, x, n + j + k]) :=
  omega_fixed_period_digit_bound 2 le_rfl K ε hε

theorem omega_dyadic_fixed_period_word_bound (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 1 ≤ k → k ≤ K →
      ∀ w : ℕ → ℤ, Function.Periodic w k →
        ¬ (∀ j : ℕ, j < ⌈ε * (n : ℝ)⌉₊ → digit[2, x, n + j] = w j) :=
  omega_fixed_period_word_bound 2 le_rfl K ε hε

local notation "radixProd[" b "," n "]" => (∏ j ∈ Finset.range n, b j)
local notation "radixDigit[" b "," x "," j "]" =>
  (⌊((radixProd[b, j + 1] : ℕ) : ℝ) * x⌋ - (b j : ℤ) * ⌊((radixProd[b, j] : ℕ) : ℝ) * x⌋)

private theorem two_pow_le_radixProd (b : ℕ → ℕ) (hb : ∀ j, 2 ≤ b j) (n : ℕ) :
    2 ^ n ≤ radixProd[b, n] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ]
    exact Nat.mul_le_mul ih (hb n)

private theorem radix_run_floor (b : ℕ → ℕ) (x : ℝ) (n L : ℕ) (e : ℤ)
    (hrun : ∀ j < L, radixDigit[b, x, n + j] = e * ((b (n + j) : ℤ) - 1)) :
    (⌊((radixProd[b, n + L] : ℕ) : ℝ) * x⌋ + e) * ((radixProd[b, n] : ℕ) : ℤ) =
      (⌊((radixProd[b, n] : ℕ) : ℝ) * x⌋ + e) * ((radixProd[b, n + L] : ℕ) : ℤ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hlast := hrun L (Nat.lt_succ_self _)
    have hprev := ih fun j hj => hrun j (Nat.lt_succ_of_lt hj)
    have hstep :
        ⌊((radixProd[b, n + L + 1] : ℕ) : ℝ) * x⌋ + e =
          (b (n + L) : ℤ) * (⌊((radixProd[b, n + L] : ℕ) : ℝ) * x⌋ + e) := by
      linear_combination hlast
    rw [← Nat.add_assoc, hstep, Finset.prod_range_succ, Nat.cast_mul, mul_assoc, hprev]
    ring

private theorem radix_run_error (b : ℕ → ℕ) (hb : ∀ j, 2 ≤ b j) (x : ℝ)
    (n L : ℕ) (e : ℤ) (he : 0 ≤ e) (he' : e ≤ 1)
    (hrun : ∀ j < L, radixDigit[b, x, n + j] = e * ((b (n + j) : ℤ) - 1)) :
    ∃ p : ℤ, |x - (p : ℝ) / ((radixProd[b, n] : ℕ) : ℝ)| ≤ 1 / ((radixProd[b, n + L] : ℕ) : ℝ) := by
  let q := radixProd[b, n]
  let Q := radixProd[b, n + L]
  let p := ⌊(q : ℝ) * x⌋ + e
  refine ⟨p, ?_⟩
  have hq : (0 : ℝ) < q := by
    exact_mod_cast (pow_pos (by decide : 0 < (2 : ℕ)) n).trans_le (two_pow_le_radixProd b hb n)
  have hQ : (0 : ℝ) < Q := by
    exact_mod_cast (pow_pos (by decide : 0 < (2 : ℕ)) (n + L)).trans_le
      (two_pow_le_radixProd b hb (n + L))
  have hf : ((⌊(Q : ℝ) * x⌋ : ℝ) + (e : ℝ)) * (q : ℝ) = (p : ℝ) * (Q : ℝ) := by
    dsimp only [p, q, Q]
    exact_mod_cast radix_run_floor b x n L e hrun
  change |x - (p : ℝ) / q| ≤ 1 / (Q : ℝ)
  rw [le_div_iff₀ hQ, ← abs_of_pos hQ, ← abs_mul, abs_le]
  have hs : (x - (p : ℝ) / q) * (Q : ℝ) =
      (Q : ℝ) * x - ((⌊(Q : ℝ) * x⌋ : ℝ) + (e : ℝ)) := by
    rw [sub_mul, div_mul_eq_mul_div₀, ← hf, mul_div_cancel_right₀ _ hq.ne', mul_comm x]
  rw [hs]
  have hfloor := Int.floor_le ((Q : ℝ) * x)
  have hceil := Int.lt_floor_add_one ((Q : ℝ) * x)
  have heR : (0 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  have heR' : (e : ℝ) ≤ 1 := by exact_mod_cast he'
  constructor <;> linarith only [hfloor, hceil, heR, heR']

/-- For arbitrary bases at least two, a subpower (S)-cofactor gives a uniform
sublogarithmic bound on zero and maximal-digit runs, including the empty run. -/
theorem omega_unbounded_mixed_radix_runs (b : ℕ → ℕ) (hb : ∀ j, 2 ≤ b j) (S : Finset ℕ)
    (hco : Tendsto (fun n : ℕ =>
      Real.log ((radixProd[b, n] / ∏ r ∈ S, r ^ (radixProd[b, n]).factorization r : ℕ) : ℝ) /
        Real.log ((radixProd[b, n] : ℕ) : ℝ)) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    ∀ᶠ n : ℕ in atTop, ∀ L : ℕ,
      ((∀ j < L, radixDigit[b, x, n + j] = 0) ∨
        (∀ j < L, radixDigit[b, x, n + j] = (b (n + j) : ℤ) - 1)) →
      Real.log (((radixProd[b, n + L] : ℕ) : ℝ) / ((radixProd[b, n] : ℕ) : ℝ)) <
        ε * Real.log ((radixProd[b, n] : ℕ) : ℝ) := by
  let x := Lemniscate.Omega
  change ∀ᶠ n : ℕ in atTop, ∀ L : ℕ,
    ((∀ j < L, radixDigit[b, x, n + j] = 0) ∨
      (∀ j < L, radixDigit[b, x, n + j] = (b (n + j) : ℤ) - 1)) →
    Real.log (((radixProd[b, n + L] : ℕ) : ℝ) / ((radixProd[b, n] : ℕ) : ℝ)) <
      ε * Real.log ((radixProd[b, n] : ℕ) : ℝ)
  simp only [← smoothPart_eq_prod] at hco
  have hco' := hco.eventually (Iio_mem_nhds (half_pos hε))
  obtain ⟨Q, hQ2, hQ⟩ := omega_partly_smooth_finite_S S (ε / 2) (half_pos hε)
  filter_upwards [hco', eventually_ge_atTop Q] with n hnco hn
  intro L hrun
  let q := radixProd[b, n]
  let q' := radixProd[b, n + L]
  let c := q / smoothPart S q
  have hqQ : Q ≤ q := hn.trans (Nat.lt_two_pow_self.le.trans (two_pow_le_radixProd b hb n))
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (one_lt_two.trans_le (hQ2.trans hqQ))
  have hqR := zero_lt_one.trans hq1
  have hq0 : 0 < q := by exact_mod_cast hqR
  have hq'R : (0 : ℝ) < q' := by
    exact_mod_cast (pow_pos (by decide : 0 < (2 : ℕ)) (n + L)).trans_le
      (two_pow_le_radixProd b hb (n + L))
  have hcprod : c * smoothPart S q = q := Nat.div_mul_cancel (smoothPart_dvd S hq0.ne')
  have hcR : (0 : ℝ) < c := by
    have hc0 : 0 < c := Nat.pos_of_ne_zero (fun hc => hq0.ne' (by simpa [hc] using hcprod.symm))
    exact_mod_cast hc0
  have hlogq := Real.log_pos hq1
  have hnco' : Real.log (c : ℝ) / Real.log (q : ℝ) < ε / 2 := hnco
  have hcpow : (c : ℝ) ≤ (q : ℝ) ^ (ε / 2) := by
    rw [← Real.log_le_log_iff hcR (Real.rpow_pos_of_pos hqR _), Real.log_rpow hqR]
    exact ((div_lt_iff₀ hlogq).mp hnco').le
  have hs : (q : ℝ) ^ (1 - ε / 2) ≤ (smoothPart S q : ℝ) := by
    rw [Real.rpow_sub hqR, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos hqR _)]
    calc
      (q : ℝ) = (smoothPart S q : ℝ) * (c : ℝ) := by
        rw [mul_comm]
        exact_mod_cast hcprod.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hcpow (Nat.cast_nonneg _)
  obtain ⟨p, hp⟩ : ∃ p : ℤ, |x - (p : ℝ) / q| ≤ 1 / (q' : ℝ) := by
    rcases hrun with hzero | htop
    · exact radix_run_error b hb x n L 0 le_rfl (by decide) (by simpa using hzero)
    · exact radix_run_error b hb x n L 1 (by decide) le_rfl (by simpa using htop)
  have hlower := hQ q hqQ p
  rw [← smoothPart_eq_prod] at hlower
  have hpow : (q : ℝ) ^ (-(1 + ε)) < 1 / (q' : ℝ) := by
    calc
      _ = (q : ℝ) ^ (1 - ε / 2) * (q : ℝ) ^ (-(2 + ε / 2)) := by
        rw [← Real.rpow_add hqR]
        congr 1
        ring
      _ ≤ (smoothPart S q : ℝ) * (q : ℝ) ^ (-(2 + ε / 2)) :=
        mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hqR.le _)
      _ < |x - (p : ℝ) / q| := hlower
      _ ≤ _ := hp
  rw [Real.rpow_neg hqR.le, one_div] at hpow
  have hlt := (inv_lt_inv₀ (Real.rpow_pos_of_pos hqR _) hq'R).mp hpow
  have hl := Real.log_lt_log hq'R hlt
  rw [Real.log_rpow hqR] at hl
  change Real.log ((q' : ℝ) / (q : ℝ)) < ε * Real.log (q : ℝ)
  rw [Real.log_div hq'R.ne' hqR.ne']
  linarith only [hl]

end LemniscateDyadic
