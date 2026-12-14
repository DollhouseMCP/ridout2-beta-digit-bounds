import LemniscateDyadic.FiniteSmooth
import LemniscateDyadic.Profiles
import Mathlib.Data.Rat.Lemmas

noncomputable section

namespace LemniscateDyadic

open MeasureTheory QuadraticPi FinitePrimes
open scoped BigOperators

theorem omega_twosided_ridout_reduced (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 → Nat.Coprime p.natAbs q →
      ((∏ b ∈ S, b ^ p.natAbs.factorization b : ℕ) : ℝ) *
        ((∏ b ∈ S, b ^ q.factorization b : ℕ) : ℝ) * (q : ℝ) ^ (-(2 + ε)) <
        |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) - (p : ℝ) / (q : ℝ)| := by
  simp only [← smoothPart_eq_prod]
  by_contra! h
  have hbad (Q : ℕ) : ∃ (p : ℤ) (q : ℕ), Q ≤ q ∧ p ≠ 0 ∧ Nat.Coprime p.natAbs q ∧
      |Lemniscate.Omega - (p : ℝ) / q| ≤
        (smoothPart S p.natAbs : ℝ) * (smoothPart S q : ℝ) * (q : ℝ) ^ (-(2 + ε)) := by
    obtain ⟨p, q, hq, hp, hcop, he⟩ := h (max Q 2) (le_max_right _ _)
    exact ⟨p, q, (le_max_left _ _).trans hq, hp, hcop, he⟩
  obtain ⟨Pq, Pp, a, ν, hd, hp, ha, hν, heff, hfamily⟩ := profiles_of_unbounded S ε hε hbad
  exact no_unbounded_twosided_profile Pq Pp a hd hp ha ν hν heff hfamily

private theorem bounded_denominator_gap (Q : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (p : ℤ) (q : ℕ), 0 < q → q < Q →
      δ ≤ |Lemniscate.Omega - (p : ℝ) / (q : ℝ)| := by
  classical
  let B := ⌈(Lemniscate.Omega + 1) * (Q : ℝ)⌉
  let candidates := insert (0, 0) ((Finset.range Q).product (Finset.Icc (-B) B))
  let error (r : ℕ × ℤ) : ℝ := |Lemniscate.Omega - (r.2 : ℝ) / (r.1 : ℝ)|
  have herror (r : ℕ × ℤ) : 0 < error r := by
    apply abs_pos.mpr
    apply sub_ne_zero.mpr
    have hi := Omega_irrational.ne_rational r.2 (r.1 : ℤ)
    simpa only [Int.cast_natCast] using hi
  obtain ⟨r, _, hmin⟩ := Finset.exists_min_image candidates error
    ⟨(0, 0), Finset.mem_insert_self _ _⟩
  refine ⟨min 1 (error r), lt_min zero_lt_one (herror r), fun p q hq hQ => ?_⟩
  by_cases he : |Lemniscate.Omega - (p : ℝ) / (q : ℝ)| ≤ 1
  · have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
    have htriangle := abs_sub_abs_le_abs_sub ((p : ℝ) / q) Lemniscate.Omega
    rw [abs_sub_comm ((p : ℝ) / q), abs_of_pos Lemniscate.Omega_pos,
      abs_div, abs_of_pos hqR] at htriangle
    have hp : |(p : ℝ)| ≤ (Lemniscate.Omega + 1) * q :=
      (div_le_iff₀ hqR).1 (by linarith only [htriangle, he])
    have hB : |(p : ℝ)| ≤ (B : ℝ) := hp.trans
      ((mul_le_mul_of_nonneg_left (by exact_mod_cast hQ.le)
        (by linarith [Lemniscate.Omega_pos])).trans (Int.le_ceil _))
    have hpI : |p| ≤ B := by
      apply (Int.cast_le (R := ℝ)).mp
      simpa only [Int.cast_abs] using hB
    have hm : (q, p) ∈ candidates := Finset.mem_insert_of_mem (Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hQ, Finset.mem_Icc.mpr (abs_le.mp hpI)⟩)
    exact (min_le_right _ _).trans (hmin _ hm)
  · exact (min_le_left _ _).trans (le_of_not_ge he)

private theorem reduce_fraction (p : ℤ) (q : ℕ) (hp : p ≠ 0) (hq : 0 < q) :
    ∃ (p' : ℤ) (q' : ℕ), p' ≠ 0 ∧ 0 < q' ∧ Nat.Coprime p'.natAbs q' ∧
      p = ((p.natAbs.gcd q : ℕ) : ℤ) * p' ∧ q = p.natAbs.gcd q * q' ∧
      (p : ℝ) / (q : ℝ) = (p' : ℝ) / (q' : ℝ) := by
  let r : ℚ := Rat.divInt p (q : ℤ)
  obtain ⟨c, hcP, hcQ⟩ := Rat.num_den_mk (q := r) (by exact_mod_cast hq.ne') rfl
  have hc0 : 0 < c := by
    have hh : 0 < c * (r.den : ℤ) := hcQ ▸ (by exact_mod_cast hq : (0 : ℤ) < q)
    exact pos_of_mul_pos_left hh (Int.natCast_nonneg _)
  have hp' : r.num ≠ 0 := fun h => hp (by simpa only [h, mul_zero] using hcP)
  have hcA : p.natAbs = c.natAbs * r.num.natAbs := by rw [hcP, Int.natAbs_mul]
  have hcN : q = c.natAbs * r.den := by
    simpa only [Int.natAbs_natCast, Int.natAbs_mul] using congrArg Int.natAbs hcQ
  have hk : p.natAbs.gcd q = c.natAbs := by
    rw [hcA, hcN, Nat.gcd_mul_left, r.reduced.gcd_eq_one, mul_one]
  have hcast : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg hc0.le
  refine ⟨r.num, r.den, hp', r.den_pos, r.reduced, ?_, hk ▸ hcN, ?_⟩
  · simpa only [hk, hcast] using hcP
  · have he : (r : ℝ) = (p : ℝ) / (q : ℝ) := by
      simp only [r, Rat.cast_divInt, Int.cast_natCast]
    exact he.symm.trans (Rat.cast_def r)

private theorem reduction_rhs_le (S : Finset ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (p p' : ℤ) (q q' k : ℕ) (hP : p = (k : ℤ) * p') (hQ : q = k * q')
    (hk : 0 < k) (hp' : p' ≠ 0) (hq' : 0 < q') :
    (smoothPart S p.natAbs : ℝ) * (smoothPart S q : ℝ) * (q : ℝ) ^ (-(2 + ε)) ≤
      (smoothPart S p'.natAbs : ℝ) * (smoothPart S q' : ℝ) * (q' : ℝ) ^ (-(2 + ε)) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hqR : 0 < (q' : ℝ) := by exact_mod_cast hq'
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk.ne'
  have hs : (smoothPart S k : ℝ) ≤ k := by exact_mod_cast smoothPart_le S hk
  have hsq : (smoothPart S k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hs _
  have hf : (k : ℝ) ^ 2 * (k : ℝ) ^ (-(2 + ε)) = (k : ℝ) ^ (-ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hkR]
    push_cast
    congr 1
    ring
  have hpow : (k : ℝ) ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk1 (neg_nonpos.mpr hε)
  rw [hP, Int.natAbs_mul, Int.natAbs_natCast, hQ,
    smoothPart_mul S hk.ne' (by simpa using hp'), smoothPart_mul S hk.ne' hq'.ne',
    Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.mul_rpow hkR.le hqR.le]
  calc
    _ = ((smoothPart S k : ℝ) ^ 2 * (k : ℝ) ^ (-(2 + ε))) *
        ((smoothPart S p'.natAbs : ℝ) * (smoothPart S q' : ℝ) * (q' : ℝ) ^ (-(2 + ε))) := by ring
    _ ≤ ((k : ℝ) ^ 2 * (k : ℝ) ^ (-(2 + ε))) * _ := by gcongr
    _ ≤ _ := by rw [hf]; exact mul_le_of_le_one_left (by positivity) hpow

theorem omega_twosided_ridout_nonzero (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 →
      ((∏ b ∈ S, b ^ p.natAbs.factorization b : ℕ) : ℝ) *
        ((∏ b ∈ S, b ^ q.factorization b : ℕ) : ℝ) * (q : ℝ) ^ (-(2 + ε)) <
        |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) - (p : ℝ) / (q : ℝ)| := by
  change ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 →
    _ < |Lemniscate.Omega - (p : ℝ) / (q : ℝ)|
  simp only [← smoothPart_eq_prod]
  obtain ⟨Q₀, _, hred⟩ := omega_twosided_ridout_reduced S ε hε
  obtain ⟨δ, hδ, hsep⟩ := bounded_denominator_gap Q₀
  have hΩ := Lemniscate.Omega_pos
  obtain ⟨Q₁, hsmall⟩ := eventually_small_negative_power hε
    (lt_min (show (0 : ℝ) < 1 / 2 by norm_num) (div_pos hδ (mul_pos (by norm_num : (0 : ℝ) < 2) hΩ)))
  refine ⟨max 2 Q₁, le_max_left _ _, fun p q hq hp => ?_⟩
  have hq0 : 0 < q := by have := (le_max_left 2 Q₁).trans hq; omega
  have hk : 0 < p.natAbs.gcd q := Nat.gcd_pos_of_pos_right _ hq0
  obtain ⟨p', q', hp', hq', hcop, hpK, hqK, he⟩ := reduce_fraction p q hp hq0
  by_cases hQ₀ : Q₀ ≤ q'
  · have hr := hred p' q' hQ₀ hp' hcop
    simp only [← smoothPart_eq_prod] at hr
    rw [he]
    exact (reduction_rhs_le S hε.le p p' q q' _ hpK hqK hk hp' hq').trans_lt hr
  · by_contra! hle
    have h := hle.trans (twosided_rhs_le S ε p q hp hq0)
    have hqsmall := hsmall q ((le_max_right _ _).trans hq)
    have ht := abs_sub_abs_le_abs_sub ((p : ℝ) / (q : ℝ)) Lemniscate.Omega
    rw [abs_of_pos hΩ, abs_sub_comm] at ht
    have hb := mul_le_mul_of_nonneg_left (hqsmall.trans_le (min_le_left _ _)).le
      (abs_nonneg ((p : ℝ) / (q : ℝ)))
    have hr : |(p : ℝ) / (q : ℝ)| ≤ 2 * Lemniscate.Omega := by linarith only [h, ht, hb]
    have hh := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hΩ)).mp
      (hqsmall.trans_le (min_le_right _ _))
    have herr : |Lemniscate.Omega - (p : ℝ) / (q : ℝ)| < δ :=
      (h.trans (mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg (Nat.cast_nonneg _) _))).trans_lt
        (by simpa only [mul_comm] using hh)
    exact (not_lt_of_ge (hsep p' q' hq' (lt_of_not_ge hQ₀))) (he ▸ herr)

theorem Internal.s_unit_bound_of_twosided {x : ℝ} (hx : 0 < x) (S : Finset ℕ)
    (hridout : ∀ η : ℝ, 0 < η → ∃ Q : ℕ, 2 ≤ Q ∧
      ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 →
        ((∏ r ∈ S, r ^ p.natAbs.factorization r : ℕ) : ℝ) *
          ((∏ r ∈ S, r ^ q.factorization r : ℕ) : ℝ) * (q : ℝ) ^ (-(2 + η)) <
          |x - (p : ℝ) / q|)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 →
      p.natAbs.primeFactors ⊆ S → q.primeFactors ⊆ S →
      (q : ℝ) ^ (-ε) < |x - (p : ℝ) / q| := by
  have he2 : 0 < ε / 2 := by positivity
  obtain ⟨Q₀, hQ₀, hbound⟩ := hridout (ε / 2) he2
  obtain ⟨Q₁, hsmall⟩ := eventually_small_negative_power he2 (lt_min (by norm_num : (0 : ℝ) < 1)
    (by linarith : 0 < x / 2))
  refine ⟨max Q₀ Q₁, hQ₀.trans (le_max_left _ _), fun p q hq hp hps hqs => ?_⟩
  have hqR : 0 < (q : ℝ) := by
    exact_mod_cast (show 0 < q from zero_lt_two.trans_le (hQ₀.trans ((le_max_left _ _).trans hq)))
  have hsq := smoothPart_eq_self_of_primeFactors_subset (by exact_mod_cast hqR) hqs
  have hsp := smoothPart_eq_self_of_primeFactors_subset (Int.natAbs_pos.mpr hp) hps
  have hb := hbound p q ((le_max_left _ _).trans hq) hp
  simp only [← smoothPart_eq_prod, hsq, hsp] at hb
  let E := (q : ℝ) ^ (-(ε / 2))
  have hE := hsmall q ((le_max_right _ _).trans hq)
  have hE0 : 0 < E := Real.rpow_pos_of_pos hqR _
  have hEE : (q : ℝ) ^ (-ε) = E * E := by
    dsimp only [E]
    rw [← Real.rpow_add hqR]
    congr 1
    ring
  by_contra! herr
  rw [hEE] at herr
  have hclose : |x - (p : ℝ) / (q : ℝ)| < x / 2 :=
    (herr.trans (mul_le_of_le_one_left hE0.le (hE.trans_le (min_le_left _ _)).le)).trans_lt
      (hE.trans_le (min_le_right _ _))
  have hratio : x / 2 ≤ (p : ℝ) / (q : ℝ) :=
    by linarith only [le_abs_self (x - (p : ℝ) / (q : ℝ)), hclose]
  have hpR : 0 < (p : ℝ) := by
    have hpq := (lt_div_iff₀ hqR).1 ((by linarith : 0 < x / 2).trans_le hratio)
    simpa only [zero_mul] using hpq
  have hrewrite : (p.natAbs : ℝ) * (q : ℝ) * (q : ℝ) ^ (-(2 + ε / 2)) =
      ((p : ℝ) / (q : ℝ)) * E := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos hpR]
    dsimp only [E]
    rw [div_eq_mul_inv (p : ℝ) (q : ℝ), ← Real.rpow_neg_one, mul_assoc, mul_assoc, ← Real.rpow_add hqR]
    nth_rw 1 [← Real.rpow_one (q : ℝ)]
    rw [← Real.rpow_add hqR]
    congr 2
    ring
  rw [hrewrite] at hb
  exact (not_lt_of_ge herr) ((mul_le_mul_of_nonneg_right
    ((hE.trans_le (min_le_right _ _)).le.trans hratio) hE0.le).trans_lt hb)

theorem omega_S_unit_ridout (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 →
      p.natAbs.primeFactors ⊆ S → q.primeFactors ⊆ S →
      (q : ℝ) ^ (-ε) <
        |2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) - (p : ℝ) / (q : ℝ)| :=
  Internal.s_unit_bound_of_twosided Lemniscate.Omega_pos S
    (omega_twosided_ridout_nonzero S) ε hε

end LemniscateDyadic
