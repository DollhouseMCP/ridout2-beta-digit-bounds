import LemniscateDyadic.Affine

namespace LemniscateDyadic

open MeasureTheory QuadraticPi FinitePrimes

/-- The linear form grows at least as fast as every fixed power of the height
with exponent below one, for all sufficiently large pairs of positive units. -/
theorem omega_S_unit_linear_form_diverges (S : Finset ℕ) (a b : ℤ)
    (ha : a ≠ 0) (hb : b ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ H : ℕ, ∀ u v : ℕ, 0 < u → 0 < v → H ≤ max u v →
      u.primeFactors ⊆ S → v.primeFactors ⊆ S →
      ((max u v : ℕ) : ℝ) ^ (1 - ε) <
        |(a : ℝ) * (u : ℝ) - (b : ℝ) * (v : ℝ) *
          (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)))| := by
  let x := Lemniscate.Omega
  let c : ℚ := (b : ℚ) / (a : ℚ)
  let y := (c : ℝ) * x
  have hc : c ≠ 0 := div_ne_zero (by exact_mod_cast hb) (by exact_mod_cast ha)
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hA : 1 ≤ |(a : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_one]
    exact_mod_cast (Int.one_le_abs ha)
  let θ := min ε (1 / 2 : ℝ)
  have hθ : 0 < θ := lt_min hε (by norm_num)
  have hθ₁ : θ ≤ 1 / 2 := min_le_right _ _
  let C := 2 * (|y| + 1)
  have hC : 1 ≤ C := by dsimp [C]; linarith [abs_nonneg y]
  obtain ⟨Q₀, _, hbound⟩ := omega_mul_rat_S_unit_ridout c hc S (θ / 2) (half_pos hθ)
  obtain ⟨Q₁, hsmall⟩ := eventually_small_negative_power (half_pos hθ)
    (inv_pos.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans_le hC) (1 - θ)))
  obtain ⟨Q₂, hfar⟩ := eventually_small_negative_power hθ (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨Q₃, hQ₃⟩ := exists_nat_ge (C * (max Q₀ Q₁ : ℕ))
  refine ⟨max Q₂ Q₃, fun u v hu hv hH huS hvS => ?_⟩
  let M := max u v
  have hM₁ : 1 ≤ (M : ℝ) := by exact_mod_cast (hu.trans_le (le_max_left u v))
  have hM := zero_lt_one.trans_le hM₁
  have hV : 0 < (v : ℝ) := by exact_mod_cast hv
  have hid : (a : ℝ) * u - (b : ℝ) * v * x = (a : ℝ) * ((u : ℝ) - (v : ℝ) * y) := by
    dsimp only [y, c]
    push_cast
    field_simp
  change (M : ℝ) ^ (1 - ε) < |(a : ℝ) * u - (b : ℝ) * v * x|
  rw [hid, abs_mul]
  apply (Real.rpow_le_rpow_of_exponent_le hM₁ (show 1 - ε ≤ 1 - θ by
    linarith only [min_le_left ε (1 / 2 : ℝ)])).trans_lt
  apply lt_of_lt_of_le _ (le_mul_of_one_le_left (abs_nonneg _) hA)
  by_cases hbal : (u : ℝ) ≤ C * v
  · have hMb : (M : ℝ) ≤ C * v := by
      rw [Nat.cast_max]
      exact max_le hbal (le_mul_of_one_le_left hV.le hC)
    have hvQ : max Q₀ Q₁ ≤ v := by
      have hQM : C * (max Q₀ Q₁ : ℕ) ≤ M :=
        hQ₃.trans (by exact_mod_cast (le_max_right Q₂ Q₃).trans hH)
      exact_mod_cast (le_of_mul_le_mul_left (hQM.trans hMb) (zero_lt_one.trans_le hC))
    have h := hbound (u : ℤ) v ((le_max_left _ _).trans hvQ) (by exact_mod_cast hu.ne')
      (by simpa only [Int.natAbs_natCast] using huS) hvS
    simp only [Int.cast_natCast] at h
    change (v : ℝ) ^ (-(θ / 2)) < |y - (u : ℝ) / v| at h
    have hlin : (v : ℝ) * (v : ℝ) ^ (-(θ / 2)) < |(v : ℝ) * (y - (u : ℝ) / v)| := by
      rw [abs_mul, abs_of_pos hV]
      exact mul_lt_mul_of_pos_left h hV
    have hvpow : (v : ℝ) * (v : ℝ) ^ (-(θ / 2)) = (v : ℝ) ^ (1 - θ / 2) := by
      nth_rw 1 [← Real.rpow_one (v : ℝ)]
      rw [← Real.rpow_add hV]
      congr 1
    have herr : (v : ℝ) * (y - (u : ℝ) / v) = (v : ℝ) * y - u := by field_simp
    rw [hvpow, herr, abs_sub_comm] at hlin
    have hcV : C ^ (1 - θ) < (v : ℝ) ^ (θ / 2) := by
      have hsmallV := hsmall v ((le_max_right _ _).trans hvQ)
      rw [Real.rpow_neg hV.le] at hsmallV
      exact (inv_lt_inv₀ (Real.rpow_pos_of_pos hV _)
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le hC) _)).mp hsmallV
    calc
      _ ≤ (C * (v : ℝ)) ^ (1 - θ) := Real.rpow_le_rpow hM.le hMb (by linarith)
      _ = C ^ (1 - θ) * (v : ℝ) ^ (1 - θ) := Real.mul_rpow (by linarith) hV.le
      _ ≤ (v : ℝ) ^ (θ / 2) * (v : ℝ) ^ (1 - θ) := by gcongr
      _ = (v : ℝ) ^ (1 - θ / 2) := by rw [← Real.rpow_add hV]; congr 1; ring
      _ < _ := hlin
  · have huv : (v : ℝ) ≤ u :=
      (le_mul_of_one_le_left hV.le hC).trans (lt_of_not_ge hbal).le
    have hMu : (M : ℝ) = u := by rw [Nat.cast_max, max_eq_left huv]
    have hhalf : (M : ℝ) / 2 ≤ |(u : ℝ) - (v : ℝ) * y| := by
      have hy : y ≤ |y| + 1 := by linarith [le_abs_self y]
      have hmul := mul_le_mul_of_nonneg_left hy hV.le
      have hb' := lt_of_not_ge hbal
      dsimp only [C] at hb'
      rw [hMu]
      exact (show (u : ℝ) / 2 ≤ (u : ℝ) - (v : ℝ) * y by nlinarith only [hmul, hb']).trans
        (le_abs_self _)
    have hf := hfar M ((le_max_left _ _).trans hH)
    calc
      _ = (M : ℝ) * (M : ℝ) ^ (-θ) := by rw [Real.rpow_sub hM, Real.rpow_one, Real.rpow_neg hM.le, div_eq_mul_inv]
      _ < (M : ℝ) / 2 := by simpa only [div_eq_mul_inv, one_mul] using mul_lt_mul_of_pos_left hf hM
      _ ≤ _ := hhalf

/-- The polynomial exponent for the unscaled ratio error is the supremum over
real exponents. Negative exponents are attainable, while positive exponents
are excluded by the two-sided bound. One prime already suffices. -/
theorem omega_S_unit_approximation_exponent_zero (S : Finset ℕ)
    (hS : ∃ r ∈ S, Nat.Prime r) :
    let x := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
    sSup {ν : ℝ | ∀ Q : ℕ, ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Q ≤ v ∧
      u.primeFactors ⊆ S ∧ v.primeFactors ⊆ S ∧
      |x - (u : ℝ) / (v : ℝ)| < (v : ℝ) ^ (-ν)} = 0 := by
  let x := Lemniscate.Omega
  let E := {ν : ℝ | ∀ Q : ℕ, ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Q ≤ v ∧
    u.primeFactors ⊆ S ∧ v.primeFactors ⊆ S ∧
    |x - (u : ℝ) / (v : ℝ)| < (v : ℝ) ^ (-ν)}
  change sSup E = 0
  have hupper : (0 : ℝ) ∈ upperBounds E := by
    intro ν hν
    by_contra! hn
    obtain ⟨Q, _, h⟩ := omega_S_unit_ridout S ν hn
    obtain ⟨u, v, hu, _, hQ, huS, hvS, he⟩ := hν Q
    exact (not_lt_of_ge (h (u : ℤ) v hQ (by exact_mod_cast hu.ne')
      (by simpa only [Int.natAbs_natCast] using huS) hvS).le) he
  have hlower (ν : ℝ) (hn : ν < 0) : ν ∈ E := by
    obtain ⟨r, hrS, hr⟩ := hS
    intro Q
    let C := |x - 1| + 1
    have hC : 0 < C := by positivity
    obtain ⟨T, hT⟩ := eventually_small_negative_power (neg_pos.mpr hn) (inv_pos.mpr hC)
    let v := r ^ (max Q T + 1)
    have hv : 0 < v := pow_pos hr.pos _
    have hV : 0 < (v : ℝ) := by exact_mod_cast hv
    have hlarge : max Q T ≤ v := (Nat.le_succ _).trans
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hr.two_le _))
    have hvS : v.primeFactors ⊆ S := by
      dsimp only [v]
      rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hr]
      exact Finset.singleton_subset_iff.mpr hrS
    refine ⟨v, v, hv, hv, (le_max_left _ _).trans hlarge, hvS, hvS, ?_⟩
    have h := hT v ((le_max_right _ _).trans hlarge)
    rw [Real.rpow_neg hV.le] at h
    rw [div_self hV.ne']
    exact (lt_add_one _).trans ((inv_lt_inv₀ (Real.rpow_pos_of_pos hV _) hC).mp h)
  refine le_antisymm (csSup_le ⟨-1, hlower (-1) (by norm_num)⟩ hupper) ?_
  apply le_of_forall_lt
  intro ν hν
  exact (show ν < ν / 2 by linarith).trans_le
    (le_csSup ⟨0, hupper⟩ (hlower (ν / 2) (by linarith)))

end LemniscateDyadic
